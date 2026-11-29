//! The relaxed planning graph and additive cost/work heuristic values.
//!
//! The graph is built once from the problem's init atoms (cost 0) and the
//! domain's instantiated action schemas, iterating to a fixpoint over the
//! additive cost/work values of every reachable ground literal.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::{Rc, Weak};

use crate::action::ActionSchema;
use crate::bindings::{AtomPattern, AtomPatternKey, Bindings, TypeContext};
use crate::chain::{self, Chain};
use crate::effect::Effect;
use crate::fasthash::{FastMap, FastSet};
use crate::flaws::OpenCondition;
use crate::formula::{Atom, Formula, Literal, LiteralRef};
use crate::instantiate::{
    instantiate_effect, instantiate_formula, instantiate_formula_expanded, precondition_consistent,
    quantified_variables, resolve,
};
use crate::params::ActionCost;
use crate::plan::{Plan, Step, StepAction, INIT_ID};
use crate::predicates::{Predicate, PredicateTable};
use crate::terms::{Object, Term, Variable};
use crate::types::Type;

pub const THRESHOLD: f32 = 0.01;

fn sum(n: i32, m: i32) -> i32 {
    if i32::MAX - n > m {
        n + m
    } else {
        i32::MAX
    }
}

#[cfg(test)]
thread_local! {
    /// Planning graphs built on this thread (tests check that lifted FDR's
    /// lifted lanes build none).
    pub static BUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/* ====================================================================== */
/* HeuristicValue */

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct HeuristicValue {
    add_cost: f32,
    add_work: i32,
    makespan: f32,
}

impl HeuristicValue {
    pub const ZERO: HeuristicValue = HeuristicValue {
        add_cost: 0.0,
        add_work: 0,
        makespan: THRESHOLD,
    };

    pub const ZERO_COST_UNIT_WORK: HeuristicValue = HeuristicValue {
        add_cost: 0.0,
        add_work: 1,
        makespan: THRESHOLD,
    };

    pub const INFINITE: HeuristicValue = HeuristicValue {
        add_cost: f32::INFINITY,
        add_work: i32::MAX,
        makespan: f32::INFINITY,
    };

    pub fn new(add_cost: f32, add_work: i32, makespan: f32) -> Self {
        HeuristicValue {
            add_cost,
            add_work,
            makespan,
        }
    }

    pub fn add_cost(&self) -> f32 {
        self.add_cost
    }

    pub fn add_work(&self) -> i32 {
        self.add_work
    }

    pub fn makespan(&self) -> f32 {
        self.makespan
    }

    pub fn zero(&self) -> bool {
        self.add_cost == 0.0
    }

    pub fn infinite(&self) -> bool {
        self.makespan == f32::INFINITY
    }

    pub fn add_assign(&mut self, v: &HeuristicValue) {
        self.add_cost += v.add_cost;
        self.add_work = sum(self.add_work, v.add_work);
        if self.makespan < v.makespan {
            self.makespan = v.makespan;
        }
    }

    pub fn increase_cost(&mut self, x: f32) {
        self.add_cost += x;
    }

    pub fn increment_work(&mut self) {
        self.add_work = sum(self.add_work, 1);
    }

    pub fn increase_makespan(&mut self, x: f32) {
        self.makespan += x;
    }
}

/// Componentwise minimum heuristic value.
pub fn hv_min(v1: HeuristicValue, v2: HeuristicValue) -> HeuristicValue {
    let (add_cost, add_work) = if v1.add_cost == v2.add_cost {
        (v1.add_cost, v1.add_work.min(v2.add_work))
    } else if v1.add_cost < v2.add_cost {
        (v1.add_cost, v1.add_work)
    } else {
        (v2.add_cost, v2.add_work)
    };
    HeuristicValue::new(add_cost, add_work, v1.makespan.min(v2.makespan))
}

/* ====================================================================== */
/* PlanningGraph */

/// Which of the graph's two relations a lookup reads: the atoms the relaxed
/// graph can achieve, or the ones it can negate.
#[derive(Debug, Clone, Copy)]
enum Relation {
    Positive,
    Negated,
}

/// A positional index over one predicate's reachable ground atoms:
/// `positions[argument]` maps an object to the atoms carrying it there, as
/// ascending indices into the predicate's atom list.
///
/// Lifted lookups resolve an open condition to an [`AtomPattern`] in which some
/// argument positions are fixed to objects. Probing the index on a fixed
/// position replaces a scan of the whole relation with a scan of one posting
/// list, which is what makes `at(truck1, ?loc)` cost the truck's locations
/// rather than every location of every truck.
#[derive(Debug, Default)]
struct AtomIndex {
    positions: Vec<FastMap<Object, Vec<u32>>>,
}

impl AtomIndex {
    fn build<'a>(atoms: impl Iterator<Item = &'a Atom>) -> AtomIndex {
        let mut positions: Vec<FastMap<Object, Vec<u32>>> = Vec::new();
        for (position, atom) in atoms.enumerate() {
            if positions.len() < atom.terms.len() {
                positions.resize_with(atom.terms.len(), FastMap::default);
            }
            for (argument, &term) in atom.terms.iter().enumerate() {
                if let Term::Object(object) = term {
                    positions[argument]
                        .entry(object)
                        .or_default()
                        .push(position as u32);
                }
            }
        }
        AtomIndex { positions }
    }

    /// The shortest posting list among the argument positions the caller has
    /// already fixed to an object, or `None` when nothing is fixed and the whole
    /// relation must be scanned. A fixed position whose object never occurs
    /// there yields an empty list, which decides the lookup outright.
    fn candidates(&self, bound: impl Iterator<Item = (usize, Object)>) -> Option<&[u32]> {
        const NONE: &[u32] = &[];
        let mut best: Option<&[u32]> = None;
        for (position, object) in bound {
            let posting = self
                .positions
                .get(position)
                .and_then(|by_object| by_object.get(&object))
                .map_or(NONE, |atoms| atoms.as_slice());
            if best.is_none_or(|shortest| posting.len() < shortest.len()) {
                best = Some(posting);
            }
            if best.is_some_and(<[u32]>::is_empty) {
                break;
            }
        }
        best
    }
}

/// The `Bindings::unify` oracle that [`PlanningGraph::for_each_match`] checks
/// [`AtomPattern::matches`] against in debug builds.
fn unifies(
    ctx: &TypeContext,
    bindings: &Bindings,
    atom: &Atom,
    step_id: usize,
    candidate: &Atom,
) -> bool {
    bindings.unify(
        ctx,
        &Literal::Atom(atom.clone()),
        step_id,
        &Literal::Atom(candidate.clone()),
        0,
    )
}

/// Groups ground atoms by predicate and indexes each resulting relation.
fn group_by_predicate<'a>(
    atoms: impl Iterator<Item = &'a Atom>,
) -> (FastMap<Predicate, Vec<Atom>>, FastMap<Predicate, AtomIndex>) {
    let mut table: FastMap<Predicate, Vec<Atom>> = FastMap::default();
    for atom in atoms {
        table.entry(atom.predicate).or_default().push(atom.clone());
    }
    let index = table
        .iter()
        .map(|(&predicate, atoms)| (predicate, AtomIndex::build(atoms.iter())))
        .collect();
    (table, index)
}

/// ADD ignores orderings and causal links. Threat refinements often share all
/// of its inputs, so keep a bounded direct-mapped cache of the exact sum. Weak
/// references prevent address reuse without retaining any search histories.
/// Steps are part of the key because they determine variable types.
struct AddPlanValue {
    bindings: Weak<Bindings>,
    steps: Option<Weak<Chain<Step>>>,
    open_conds: Option<Weak<Chain<OpenCondition>>>,
    value: (f32, i32),
}

struct GroundLiteralValue {
    formula: Weak<Formula>,
    value: HeuristicValue,
}

#[derive(Default)]
struct PatternValues {
    values: FastMap<(Predicate, AtomPatternKey), HeuristicValue>,
    key_bytes: usize,
}

pub struct PlanningGraph {
    atom_values: FastMap<Atom, HeuristicValue>,
    negation_values: FastMap<Atom, HeuristicValue>,
    predicate_atoms: FastMap<Predicate, Vec<Atom>>,
    predicate_negations: FastMap<Predicate, Vec<Atom>>,
    /// The atoms true in the initial state, distinct from "reachable at zero
    /// cost" once zero-cost actions exist.
    init_atoms: FastSet<Atom>,
    /// Positional indexes over the two relations above, parallel to them.
    atom_index: FastMap<Predicate, AtomIndex>,
    negation_index: FastMap<Predicate, AtomIndex>,
    /// The ground actions the graph was built from (for relaxed-plan extraction
    /// by the Relax heuristic; unused by the additive heuristics).
    actions: Vec<Rc<StepAction>>,
    /// Predicate -> `(action index, effect index)` of every positive add effect,
    /// for finding achievers of a goal atom during relaxed-plan extraction.
    pos_achievers: FastMap<Predicate, Vec<(usize, usize)>>,
    /// The positive precondition atoms of each entry of `actions`, parallel to
    /// it. A ground action's precondition never changes, but relaxed-plan
    /// extraction costs every candidate achiever of every subgoal at every node,
    /// so collecting them on demand meant an allocation and a deep atom clone
    /// per candidate, almost all of it thrown away.
    action_pre_atoms: Vec<Vec<Atom>>,
    add_plan_values: RefCell<Vec<Option<AddPlanValue>>>,
    positive_pattern_values: RefCell<PatternValues>,
    ground_pattern_probe: RefCell<Atom>,
    ground_literal_values: RefCell<Vec<Option<GroundLiteralValue>>>,
}

impl PlanningGraph {
    /// Exact ADD cost/work totals, preserving the original left-to-right
    /// floating-point accumulation and saturation. ADDR must not use this:
    /// its reuse test also depends on the plan's orderings.
    pub(crate) fn additive_plan_value(
        &self,
        predicates: &PredicateTable,
        ctx: &TypeContext,
        plan: &Plan,
    ) -> (f32, i32) {
        let bindings = Rc::as_ptr(&plan.bindings);
        let steps = plan.steps.as_ref().map(Rc::as_ptr);
        let opens = plan.open_conds.as_ref().map(Rc::as_ptr);
        let hash = (bindings as usize >> 4)
            ^ (steps.map_or(0, |p| p as usize) >> 4).rotate_left(7)
            ^ (opens.map_or(0, |p| p as usize) >> 4).rotate_left(17);
        let slot = (hash as u64).wrapping_mul(0x517cc1b727220a95) >> 56;
        let mut cache = self.add_plan_values.borrow_mut();
        if cache.is_empty() {
            cache.resize_with(256, || None);
        }
        let entry = &mut cache[slot as usize];
        if let Some(entry) = entry {
            if entry.bindings.as_ptr() == bindings
                && entry.steps.as_ref().map(Weak::as_ptr) == steps
                && entry.open_conds.as_ref().map(Weak::as_ptr) == opens
            {
                return entry.value;
            }
        }
        let mut cost = 0.0f32;
        let mut work = 0i32;
        for oc in chain::iter(plan.open_conds()) {
            let (v, _) = shared_formula_value(
                self,
                predicates,
                ctx,
                plan,
                &oc.condition,
                oc.step_id,
                false,
            );
            cost += v.add_cost();
            work = sum(work, v.add_work());
            if cost >= i32::MAX as f32 && work == i32::MAX {
                break;
            }
        }
        *entry = Some(AddPlanValue {
            bindings: Rc::downgrade(&plan.bindings),
            steps: plan.steps.as_ref().map(Rc::downgrade),
            open_conds: plan.open_conds.as_ref().map(Rc::downgrade),
            value: (cost, work),
        });
        (cost, work)
    }

    /// Builds the relaxed planning graph from `init_action` (which carries the
    /// init atoms as positive effects) and the ground action instantiations.
    pub fn build(
        predicates: &PredicateTable,
        init_action: &Rc<StepAction>,
        actions: &[Rc<StepAction>],
    ) -> PlanningGraph {
        #[cfg(test)]
        BUILDS.with(|c| c.set(c.get() + 1));
        let mut pg = PlanningGraph {
            atom_values: FastMap::default(),
            negation_values: FastMap::default(),
            predicate_atoms: FastMap::default(),
            predicate_negations: FastMap::default(),
            init_atoms: FastSet::default(),
            atom_index: FastMap::default(),
            negation_index: FastMap::default(),
            actions: Vec::new(),
            pos_achievers: FastMap::default(),
            action_pre_atoms: Vec::new(),
            add_plan_values: RefCell::new(Vec::new()),
            positive_pattern_values: RefCell::new(PatternValues::default()),
            ground_pattern_probe: RefCell::new(Atom {
                predicate: Predicate(0),
                terms: Vec::new(),
            }),
            ground_literal_values: RefCell::new(Vec::new()),
        };

        // Add initial conditions at level 0 (heuristics.cc:471-485).
        for effect in init_action.effects.iter() {
            let atom = effect.literal.atom().clone();
            if !effect.literal.negative() {
                pg.init_atoms.insert(atom.clone());
            }
            if predicates.is_static(atom.predicate) {
                pg.atom_values.entry(atom).or_insert(HeuristicValue::ZERO);
            } else {
                pg.atom_values
                    .entry(atom)
                    .or_insert(HeuristicValue::ZERO_COST_UNIT_WORK);
            }
        }

        // Generate the rest of the levels until no change occurs
        // (heuristics.cc:517-700).
        loop {
            let mut changed = false;
            let mut new_atom_values: FastMap<Atom, HeuristicValue> = FastMap::default();
            let mut new_negation_values: FastMap<Atom, HeuristicValue> = FastMap::default();

            for action in actions {
                // Precondition value at this level (bindings = NULL: ground).
                let (pre_value, _start_value) =
                    pg.ground_formula_value(predicates, &action.precondition);
                // start_value.infinite() == pre_value.infinite() in the
                // classical (instantaneous) case, so guard on pre_value.
                if pre_value.infinite() {
                    continue;
                }
                for effect in action.effects.iter() {
                    let (mut cond_value, _cvs) =
                        pg.ground_formula_value(predicates, &effect.condition);
                    if cond_value.infinite() {
                        continue;
                    }
                    // Effect condition achievable: add the precondition value.
                    cond_value.add_assign(&pre_value);
                    // Makespan remains a classical unit layer; additive cost
                    // uses the task's declared action cost.
                    cond_value.increase_makespan(THRESHOLD);
                    cond_value.increase_cost(action.cost as f32);

                    let literal = &effect.literal;
                    match literal {
                        Literal::Atom(atom) => {
                            let existing = new_atom_values
                                .get(atom)
                                .or_else(|| pg.atom_values.get(atom))
                                .copied();
                            match existing {
                                None => {
                                    let mut new_value = cond_value;
                                    new_value.increment_work();
                                    new_atom_values.insert(atom.clone(), new_value);
                                    changed = true;
                                }
                                Some(old_value) => {
                                    let mut new_value = cond_value;
                                    new_value.increment_work();
                                    new_value = hv_min(new_value, old_value);
                                    if new_value != old_value {
                                        new_atom_values.insert(atom.clone(), new_value);
                                        changed = true;
                                    }
                                }
                            }
                        }
                        Literal::Negation(atom) => {
                            let existing = new_negation_values
                                .get(atom)
                                .or_else(|| pg.negation_values.get(atom))
                                .copied();
                            match existing {
                                None => {
                                    // A negation is free unless the atom starts true.
                                    if pg.init_atoms.contains(atom) {
                                        let mut new_value = cond_value;
                                        new_value.increment_work();
                                        new_negation_values.insert(atom.clone(), new_value);
                                        changed = true;
                                    }
                                }
                                Some(old_value) => {
                                    let mut new_value = cond_value;
                                    new_value.increment_work();
                                    new_value = hv_min(new_value, old_value);
                                    if new_value != old_value {
                                        new_negation_values.insert(atom.clone(), new_value);
                                        changed = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            for (atom, value) in new_atom_values {
                pg.atom_values.insert(atom, value);
            }
            for (atom, value) in new_negation_values {
                pg.negation_values.insert(atom, value);
            }

            if !changed {
                break;
            }
        }

        // Map predicates to achievable ground atoms (heuristics.cc:702-718).
        let (atoms, atom_index) = group_by_predicate(pg.atom_values.keys());
        pg.predicate_atoms = atoms;
        pg.atom_index = atom_index;
        let (negations, negation_index) = group_by_predicate(pg.negation_values.keys());
        pg.predicate_negations = negations;
        pg.negation_index = negation_index;

        // Index positive add effects by predicate for relaxed-plan extraction.
        pg.actions = actions.to_vec();
        pg.cache_precondition_atoms();
        for (ai, action) in pg.actions.iter().enumerate() {
            for (ei, effect) in action.effects.iter().enumerate() {
                if let Literal::Atom(a) = &effect.literal {
                    pg.pos_achievers
                        .entry(a.predicate)
                        .or_default()
                        .push((ai, ei));
                }
            }
        }

        pg
    }

    /// Builds the relaxed planning graph from `init_action` and a set of action
    /// `schemas`, without pre-grounding them. For each fixpoint iteration, each
    /// schema is applied to every type-compatible parameter tuple; only tuples
    /// whose precondition is achievable at the current level are processed. This
    /// avoids the O(n^m) upfront grounding cost while producing identical
    /// `atom_values` to `build`.
    ///
    /// `get_objects(ty)` must return all problem objects of (sub)type `ty`.
    pub fn build_from_schemas(
        predicates: &PredicateTable,
        init_action: &Rc<StepAction>,
        schemas: &[ActionSchema],
        get_objects: impl Fn(Type) -> Vec<Object>,
        cost_model: ActionCost,
        task_costs: bool,
    ) -> PlanningGraph {
        Self::build_from_schemas_with_relaxed_plan(
            predicates,
            init_action,
            schemas,
            get_objects,
            cost_model,
            task_costs,
            true,
        )
    }

    /// Search only needs to retain reachable ground actions for RELAX/RELAXR.
    /// Additive ranking, flaw selection and reachability pruning use the
    /// literal values and indexes, which are built identically in either mode.
    pub(crate) fn build_from_schemas_with_relaxed_plan(
        predicates: &PredicateTable,
        init_action: &Rc<StepAction>,
        schemas: &[ActionSchema],
        get_objects: impl Fn(Type) -> Vec<Object>,
        cost_model: ActionCost,
        task_costs: bool,
        include_relaxed_plan: bool,
    ) -> PlanningGraph {
        #[cfg(test)]
        BUILDS.with(|c| c.set(c.get() + 1));
        let mut pg = PlanningGraph {
            atom_values: FastMap::default(),
            negation_values: FastMap::default(),
            predicate_atoms: FastMap::default(),
            predicate_negations: FastMap::default(),
            init_atoms: FastSet::default(),
            atom_index: FastMap::default(),
            negation_index: FastMap::default(),
            actions: Vec::new(),
            pos_achievers: FastMap::default(),
            action_pre_atoms: Vec::new(),
            add_plan_values: RefCell::new(Vec::new()),
            positive_pattern_values: RefCell::new(PatternValues::default()),
            ground_pattern_probe: RefCell::new(Atom {
                predicate: Predicate(0),
                terms: Vec::new(),
            }),
            ground_literal_values: RefCell::new(Vec::new()),
        };

        // Initialise level 0 from the init atoms.
        for effect in init_action.effects.iter() {
            let atom = effect.literal.atom().clone();
            if !effect.literal.negative() {
                pg.init_atoms.insert(atom.clone());
            }
            if predicates.is_static(atom.predicate) {
                pg.atom_values.entry(atom).or_insert(HeuristicValue::ZERO);
            } else {
                pg.atom_values
                    .entry(atom)
                    .or_insert(HeuristicValue::ZERO_COST_UNIT_WORK);
            }
        }

        // Pre-compute the compatible-object lists for every type that appears
        // as a schema parameter, so `get_objects` is called at most once per type.
        let mut type_domains: FastMap<Type, Vec<Object>> = FastMap::default();
        let mut quantified: Vec<Variable> = Vec::new();
        for schema in schemas {
            // Quantified-effect variables are enumerated just like parameters,
            // so their types need a domain as well. So do the variables bound by
            // a quantifier in a precondition or an effect guard, which the graph
            // expands over their domains rather than leaving free.
            quantified.clear();
            quantified_variables(&schema.precondition, &mut quantified);
            for effect in &schema.effects {
                quantified_variables(&effect.condition, &mut quantified);
            }
            let vars = schema
                .parameters
                .iter()
                .chain(schema.effects.iter().flat_map(|e| e.parameters.iter()))
                .chain(quantified.iter());
            for &v in vars {
                let Some(&ty) = schema.var_types.get(v.0 as usize) else {
                    continue;
                };
                type_domains.entry(ty).or_insert_with(|| get_objects(ty));
            }
        }
        let type_sets: FastMap<Type, FastSet<Object>> = type_domains
            .iter()
            .map(|(ty, objs)| (*ty, objs.iter().copied().collect()))
            .collect();

        // Normalise ordinary formulas once, instead of allocating a ground
        // formula for every tuple on every fixpoint iteration.
        let formulas: Vec<_> = schemas.iter().map(SchemaFormulas::new).collect();
        let mut scratch = Atom {
            predicate: Predicate(0),
            terms: Vec::new(),
        };

        // Fixpoint.
        loop {
            let mut changed = false;
            let mut new_atom_values: FastMap<Atom, HeuristicValue> = FastMap::default();
            let mut new_negation_values: FastMap<Atom, HeuristicValue> = FastMap::default();
            let atoms_by_pred = atoms_by_predicate(&pg.atom_values, predicates.len());

            for (schema, formulas) in schemas.iter().zip(&formulas) {
                let action_cost = if task_costs {
                    cost_model.resolve(schema.cost)
                } else {
                    1
                };
                let mut je = JoinEnum::new(schema, &atoms_by_pred, &type_domains, &type_sets);
                je.run(&mut |subst, _tuple| {
                    apply_schema_tuple(
                        schema,
                        action_cost,
                        subst,
                        formulas,
                        &mut scratch,
                        &pg,
                        predicates,
                        &atoms_by_pred,
                        &type_domains,
                        &type_sets,
                        &mut new_atom_values,
                        &mut new_negation_values,
                        &mut changed,
                    );
                });
            }

            for (atom, value) in new_atom_values {
                pg.atom_values.insert(atom, value);
            }
            for (atom, value) in new_negation_values {
                pg.negation_values.insert(atom, value);
            }

            if !changed {
                break;
            }
        }

        // Build predicate-to-atom indexes (same as `build`).
        let (atoms, atom_index) = group_by_predicate(pg.atom_values.keys());
        pg.predicate_atoms = atoms;
        pg.atom_index = atom_index;
        let (negations, negation_index) = group_by_predicate(pg.negation_values.keys());
        pg.predicate_negations = negations;
        pg.negation_index = negation_index;

        if !include_relaxed_plan {
            return pg;
        }

        // Collect the reachable ground actions for relaxed-plan extraction.
        // Only tuples whose precondition has finite value at convergence are
        // included, which is the same subset that `cheapest_achiever` would
        // accept from a full ground-action list.
        let mut reachable_actions: Vec<Rc<StepAction>> = Vec::new();
        let atoms_by_pred = atoms_by_predicate(&pg.atom_values, predicates.len());
        for schema in schemas {
            let mut je = JoinEnum::new(schema, &atoms_by_pred, &type_domains, &type_sets);
            je.run(&mut |subst, tuple| {
                collect_reachable_tuple(
                    schema,
                    subst,
                    tuple,
                    &pg,
                    predicates,
                    &type_domains,
                    &mut reachable_actions,
                );
            });
        }
        pg.actions = reachable_actions;
        pg.cache_precondition_atoms();

        // Index positive add effects for relaxed-plan extraction.
        for (ai, action) in pg.actions.iter().enumerate() {
            for (ei, effect) in action.effects.iter().enumerate() {
                if let Literal::Atom(a) = &effect.literal {
                    pg.pos_achievers
                        .entry(a.predicate)
                        .or_default()
                        .push((ai, ei));
                }
            }
        }

        pg
    }

    /// Compact reachable parameter relations, without materialising ground
    /// actions or their effects. Simple independent precondition groups avoid
    /// enumeration of their Cartesian product. An oversized logical relation
    /// is still omitted in full: keeping a prefix would make pruning unsound.
    pub(crate) fn joint_parameter_domains(
        &self,
        schemas: &[ActionSchema],
        predicates: &PredicateTable,
        get_objects: impl Fn(Type) -> Vec<Object>,
    ) -> crate::joint_domains::JointDomains {
        self.joint_parameter_domains_with_limit(schemas, predicates, get_objects, 2 * 1024 * 1024)
    }

    pub(crate) fn joint_parameter_domains_with_limit(
        &self,
        schemas: &[ActionSchema],
        predicates: &PredicateTable,
        get_objects: impl Fn(Type) -> Vec<Object>,
        remaining_cells: usize,
    ) -> crate::joint_domains::JointDomains {
        self.joint_parameter_domains_impl(schemas, predicates, get_objects, remaining_cells, true)
    }

    #[cfg(test)]
    pub(crate) fn joint_parameter_domains_reference(
        &self,
        schemas: &[ActionSchema],
        predicates: &PredicateTable,
        get_objects: impl Fn(Type) -> Vec<Object>,
        remaining_cells: usize,
    ) -> crate::joint_domains::JointDomains {
        self.joint_parameter_domains_impl(schemas, predicates, get_objects, remaining_cells, false)
    }

    fn joint_parameter_domains_impl(
        &self,
        schemas: &[ActionSchema],
        predicates: &PredicateTable,
        get_objects: impl Fn(Type) -> Vec<Object>,
        mut remaining_cells: usize,
        direct_groups: bool,
    ) -> crate::joint_domains::JointDomains {
        let mut type_domains = FastMap::default();
        for schema in schemas {
            let mut vars = schema.parameters.clone();
            quantified_variables(&schema.precondition, &mut vars);
            for var in vars {
                let ty = schema.var_types[var.0 as usize];
                type_domains.entry(ty).or_insert_with(|| get_objects(ty));
            }
        }
        let type_sets = type_domains
            .iter()
            .map(|(ty, objects)| (*ty, objects.iter().copied().collect()))
            .collect();
        let atoms = atoms_by_predicate(&self.atom_values, predicates.len());
        let mut domains = crate::joint_domains::JointDomains::default();
        // The default budget retains at most 8 MiB of tuple cells and 16 MiB
        // of positional postings, plus per-schema metadata. This bounds table
        // storage, not the work of reachability enumeration. Optional Cartesian
        // projections retain at most another copy of that tuple/posting budget.
        for schema in schemas {
            let arity = schema.parameters.len();
            // AtomPattern uses u8 equality-class IDs.
            if arity > 256 || remaining_cells == 0 {
                continue;
            }
            if let Some(parts) = direct_groups
                .then(|| parameter_components(schema))
                .flatten()
            {
                let mut groups = Vec::new();
                let row_limit = remaining_cells / arity;
                for part in parts {
                    let mut cells = Vec::new();
                    let mut rows = 0;
                    let mut join = JoinEnum::over(
                        &schema.var_types,
                        &part.params,
                        &part.precondition,
                        &atoms,
                        &type_domains,
                        &type_sets,
                    );
                    join.run(&mut |subst, tuple| {
                        if rows > row_limit || !precondition_consistent(&part.precondition, subst) {
                            return;
                        }
                        let pre = instantiate_formula_expanded(
                            &part.precondition,
                            &mut subst.to_vec(),
                            &schema.var_types,
                            &type_domains,
                        );
                        if self.ground_formula_value(predicates, &pre).0.infinite() {
                            return;
                        }
                        rows += 1;
                        if rows <= row_limit {
                            cells.extend_from_slice(tuple);
                        }
                    });
                    groups.push(crate::joint_domains::ParameterGroup {
                        columns: part.columns,
                        cells,
                        rows,
                    });
                }
                // Even if one factor exceeded the budget, an empty factor makes
                // the whole product empty. Preserve that rejection and charge
                // the same logical Cartesian size as the original constructor.
                let rows = if groups.iter().any(|g| g.rows == 0) {
                    Some(0)
                } else {
                    groups.iter().try_fold(1usize, |n, g| n.checked_mul(g.rows))
                };
                if let Some(rows) = rows.filter(|&n| n <= row_limit) {
                    remaining_cells -= rows * arity;
                    domains.insert_product(schema.name.clone(), arity, groups, rows);
                }
                continue;
            }
            let mut tuples = Vec::new();
            let mut rows = 0;
            let mut overflow = false;
            let mut join = JoinEnum::new(schema, &atoms, &type_domains, &type_sets);
            join.run(&mut |subst, tuple| {
                if overflow || !precondition_consistent(&schema.precondition, subst) {
                    return;
                }
                let mut expanded = subst.to_vec();
                let pre = instantiate_formula_expanded(
                    &schema.precondition,
                    &mut expanded,
                    &schema.var_types,
                    &type_domains,
                );
                if self.ground_formula_value(predicates, &pre).0.infinite() {
                    return;
                }
                if (rows + 1) * arity.max(1) > remaining_cells {
                    overflow = true;
                    return;
                }
                tuples.extend_from_slice(tuple);
                rows += 1;
            });
            if !overflow {
                remaining_cells -= rows * arity.max(1);
                domains.insert(schema.name.clone(), arity, tuples, rows);
            }
        }
        domains
    }

    /// Visits the reachable atoms of `predicate` that unify with `pattern`,
    /// narrowing the scan through the positional index whenever the pattern
    /// fixes an argument; `visit` returns `false` to stop early. Visit order
    /// matches a full relation scan, because posting lists are built in
    /// relation order, so callers that break ties by position are unaffected.
    ///
    /// Debug builds cross-check each visited candidate against `unifies`, and
    /// check that narrowing dropped no atom the full scan would have matched.
    fn for_each_match(
        &self,
        relation: Relation,
        predicate: Predicate,
        ctx: &TypeContext,
        pattern: &mut AtomPattern,
        unifies: impl Fn(&Atom) -> bool,
        mut visit: impl FnMut(&Atom) -> bool,
    ) {
        let (table, index) = match relation {
            Relation::Positive => (&self.predicate_atoms, &self.atom_index),
            Relation::Negated => (&self.predicate_negations, &self.negation_index),
        };
        let Some(atoms) = table.get(&predicate) else {
            return;
        };
        let candidates = index
            .get(&predicate)
            .and_then(|index| index.candidates(pattern.bound_positions()));

        #[cfg(debug_assertions)]
        if let Some(candidates) = candidates {
            for (position, atom) in atoms.iter().enumerate() {
                assert!(
                    !pattern.matches(ctx, &atom.terms) || candidates.contains(&(position as u32)),
                    "the positional index dropped a matching atom"
                );
            }
        }

        let mut scan = |atom: &Atom| {
            let matched = pattern.matches(ctx, &atom.terms);
            debug_assert_eq!(
                matched,
                unifies(atom),
                "AtomPattern::matches diverged from Bindings::unify"
            );
            !matched || visit(atom)
        };
        match candidates {
            Some(candidates) => {
                for &position in candidates {
                    if !scan(&atoms[position as usize]) {
                        return;
                    }
                }
            }
            None => {
                for atom in atoms {
                    if !scan(atom) {
                        return;
                    }
                }
            }
        }
    }

    pub fn heuristic_value_atom(
        &self,
        atom: &Atom,
        step_id: usize,
        bindings: Option<(&TypeContext, &Bindings)>,
    ) -> HeuristicValue {
        match bindings {
            None => self
                .atom_values
                .get(atom)
                .copied()
                .unwrap_or(HeuristicValue::INFINITE),
            Some(_) if atom.ground() => {
                // Already ground before any binding lookup: the atom is its own
                // resolution, so answer from the table without building a
                // pattern. Ground search reaches this on every evaluation.
                self.heuristic_value_atom(atom, 0, None)
            }
            Some((ctx, b)) => {
                // Take minimum value over ground atoms that unify. The pattern
                // is resolved against the bindings once; per-candidate matching
                // is then cheap positional checks instead of full unification.
                let mut pattern = b.resolve_pattern(ctx, &atom.terms, step_id);
                self.positive_value_for(atom, step_id, ctx, b, &mut pattern)
            }
        }
    }

    /// Fully resolved patterns need a temporary atom only for the hash lookup.
    /// Reuse its terms between probes, but do not retain an unusually large
    /// predicate's allocation for the rest of the search.
    fn ground_pattern_value(
        &self,
        predicate: Predicate,
        pattern: &AtomPattern,
        negative: bool,
    ) -> HeuristicValue {
        debug_assert!(pattern.is_fully_bound());
        let mut probe = self.ground_pattern_probe.borrow_mut();
        probe.predicate = predicate;
        pattern.copy_object_terms(&mut probe.terms);
        // The bindings-free lookups neither resolve patterns nor borrow the
        // probe, so this borrow cannot be reentered.
        let value = if negative {
            self.heuristic_value_negation(&probe, 0, None)
        } else {
            self.heuristic_value_atom(&probe, 0, None)
        };
        if probe.terms.capacity() > 256 {
            probe.terms = Vec::new();
        }
        value
    }

    /// Minimum value over the reachable ground atoms `pattern` admits. Split out
    /// of [`PlanningGraph::heuristic_value_atom`] so [`Self::heuristic_value_negation`]
    /// can reuse an already-resolved pattern instead of resolving it twice.
    fn positive_value_for(
        &self,
        atom: &Atom,
        step_id: usize,
        ctx: &TypeContext,
        b: &Bindings,
        pattern: &mut AtomPattern,
    ) -> HeuristicValue {
        if pattern.is_fully_bound() {
            return self.ground_pattern_value(atom.predicate, pattern, false);
        }
        // Different steps and binding histories often admit exactly the same
        // ground tuples. Cache only larger relations, where avoiding the scan
        // repays forming a canonical key. Types, repeated variables, exclusions
        // and inequalities all participate in that key.
        let key = self
            .predicate_atoms
            .get(&atom.predicate)
            .filter(|atoms| atoms.len() >= 32)
            .map(|_| (atom.predicate, pattern.table_cache_key()));
        if let Some(key) = &key {
            if let Some(value) = self.positive_pattern_values.borrow().values.get(key) {
                return *value;
            }
        }
        let mut value = HeuristicValue::INFINITE;
        self.for_each_match(
            Relation::Positive,
            atom.predicate,
            ctx,
            pattern,
            |candidate| unifies(ctx, b, atom, step_id, candidate),
            |candidate| {
                value = hv_min(value, self.heuristic_value_atom(candidate, 0, None));
                !value.zero()
            },
        );
        if let Some(key) = key {
            let bytes = key.1.storage_bytes();
            if bytes <= 64 * 1024 {
                let mut cache = self.positive_pattern_values.borrow_mut();
                if cache.values.len() >= 256 || cache.key_bytes + bytes > 64 * 1024 {
                    cache.values.clear();
                    cache.key_bytes = 0;
                }
                cache.key_bytes += bytes;
                cache.values.insert(key, value);
            }
        }
        value
    }

    pub fn heuristic_value_negation(
        &self,
        atom: &Atom,
        step_id: usize,
        bindings: Option<(&TypeContext, &Bindings)>,
    ) -> HeuristicValue {
        match bindings {
            None => {
                if let Some(v) = self.negation_values.get(atom) {
                    *v
                } else if self.init_atoms.contains(atom) {
                    // True from the start and nothing achieves its negation.
                    HeuristicValue::INFINITE
                } else {
                    // False from the start: the negation costs nothing.
                    HeuristicValue::ZERO_COST_UNIT_WORK
                }
            }
            // Already ground: preserve the bindings-aware closed-world shortcut, but
            // charge the cost of the negation when an action must achieve it.
            Some(_) if atom.ground() => {
                let positive = self.heuristic_value_atom(atom, 0, None);
                if !positive.zero() {
                    return HeuristicValue::ZERO;
                }
                if let Some(value) = self.negation_values.get(atom) {
                    *value
                } else if self.init_atoms.contains(atom) {
                    HeuristicValue::INFINITE
                } else {
                    HeuristicValue::ZERO_COST_UNIT_WORK
                }
            }
            Some((ctx, b)) => {
                let mut pattern = b.resolve_pattern(ctx, &atom.terms, step_id);
                if !self
                    .positive_value_for(atom, step_id, ctx, b, &mut pattern)
                    .zero()
                {
                    return HeuristicValue::ZERO;
                }
                if pattern.is_fully_bound() {
                    return self.ground_pattern_value(atom.predicate, &pattern, true);
                }
                let mut value = HeuristicValue::INFINITE;
                self.for_each_match(
                    Relation::Negated,
                    atom.predicate,
                    ctx,
                    &mut pattern,
                    |candidate| unifies(ctx, b, atom, step_id, candidate),
                    |candidate| {
                        value = hv_min(value, self.heuristic_value_negation(candidate, 0, None));
                        !value.zero()
                    },
                );
                if value.zero() {
                    return value;
                }
                // No action achieves the negation, but a tuple simply absent
                // from the relation is free by the closed-world assumption. A
                // partially-bound pattern can't enumerate the complement, so
                // count matches that are true initially and compare against
                // the tuples the pattern admits: any surplus is a false atom.
                let mut initially_true = 0u64;
                self.for_each_match(
                    Relation::Positive,
                    atom.predicate,
                    ctx,
                    &mut pattern,
                    |candidate| unifies(ctx, b, atom, step_id, candidate),
                    |candidate| {
                        if self.init_atoms.contains(candidate) {
                            initially_true += 1;
                        }
                        true
                    },
                );
                if pattern.admitted_tuples(ctx) > initially_true {
                    value = hv_min(value, HeuristicValue::ZERO_COST_UNIT_WORK);
                }
                value
            }
        }
    }

    /// Heuristic value of a ground formula (bindings = NULL), used during graph
    /// construction. Returns `(h, hs)`.
    fn ground_formula_value(
        &self,
        predicates: &PredicateTable,
        formula: &Formula,
    ) -> (HeuristicValue, HeuristicValue) {
        formula_heuristic_value(self, predicates, formula, 0, None)
    }
}

/* ====================================================================== */
/* Per-formula heuristic value. */

/// Computes `(h, hs)` for a formula, resolving atoms through `bindings` when
/// present. `hs` (the makespan companion) is computed identically in the
/// classical subset.
#[allow(clippy::only_used_in_recursion)]
pub fn formula_heuristic_value(
    pg: &PlanningGraph,
    predicates: &PredicateTable,
    formula: &Formula,
    step_id: usize,
    bindings: Option<(&TypeContext, &Bindings)>,
) -> (HeuristicValue, HeuristicValue) {
    match formula {
        // Constant::heuristic_value.
        Formula::True | Formula::False => (HeuristicValue::ZERO, HeuristicValue::ZERO),
        // Atom::heuristic_value.
        Formula::Atom(atom) => {
            let v = pg.heuristic_value_atom(atom, step_id, bindings);
            (v, v)
        }
        // Negation::heuristic_value.
        Formula::Negation(atom) => {
            let v = pg.heuristic_value_negation(atom, step_id, bindings);
            (v, v)
        }
        // Equality::heuristic_value / Inequality::heuristic_value.
        Formula::Equality { .. } | Formula::Inequality { .. } => {
            let consistent = match bindings {
                None => true,
                Some((ctx, b)) => binding_consistent(ctx, b, formula, step_id),
            };
            if consistent {
                (HeuristicValue::ZERO, HeuristicValue::ZERO)
            } else {
                (HeuristicValue::INFINITE, HeuristicValue::INFINITE)
            }
        }
        // Conjunction::heuristic_value (sum, short-circuit on infinite).
        Formula::Conjunction(cs) => {
            let mut h = HeuristicValue::ZERO;
            let mut hs = HeuristicValue::ZERO;
            for f in cs {
                if h.infinite() {
                    break;
                }
                let (hi, hsi) = formula_heuristic_value(pg, predicates, f, step_id, bindings);
                h.add_assign(&hi);
                hs.add_assign(&hsi);
            }
            (h, hs)
        }
        // Disjunction::heuristic_value (min, short-circuit on zero).
        Formula::Disjunction(ds) => {
            let mut h = HeuristicValue::INFINITE;
            let mut hs = HeuristicValue::INFINITE;
            for f in ds {
                if h.zero() {
                    break;
                }
                let (hi, hsi) = formula_heuristic_value(pg, predicates, f, step_id, bindings);
                h = hv_min(h, hi);
                hs = hv_min(hs, hsi);
            }
            (h, hs)
        }
        // Exists::heuristic_value.
        Formula::Exists { body, .. } => {
            formula_heuristic_value(pg, predicates, body, step_id, bindings)
        }
        // Forall::heuristic_value (universal base; classical subset never builds
        // quantified goal conditions, so evaluate the body directly).
        Formula::Forall { body, .. } => {
            formula_heuristic_value(pg, predicates, body, step_id, bindings)
        }
    }
}

/// A ground literal's bindings-aware ADD value is independent of the plan and
/// step. Cache shared formulas by weak identity to avoid repeatedly hashing
/// their terms without retaining discarded formulas or search histories.
#[inline]
#[allow(clippy::too_many_arguments)]
pub(crate) fn shared_formula_value(
    pg: &PlanningGraph,
    predicates: &PredicateTable,
    ctx: &TypeContext,
    plan: &Plan,
    formula: &Rc<Formula>,
    step_id: usize,
    reuse: bool,
) -> (HeuristicValue, HeuristicValue) {
    // Most lifted literals are unbound. Bypass the cache before hashing their
    // identities; ground literals can share the same value in either mode.
    let ground_literal = !reuse
        && matches!(formula.as_ref(), Formula::Atom(atom) | Formula::Negation(atom) if atom.ground());
    if ground_literal {
        let pointer = Rc::as_ptr(formula);
        let slot =
            (((pointer as usize >> 4) as u64).wrapping_mul(0x517cc1b727220a95) >> 56) as usize;
        let mut cache = pg.ground_literal_values.borrow_mut();
        if let Some(Some(entry)) = cache.get(slot) {
            if entry.formula.as_ptr() == pointer {
                return (entry.value, entry.value);
            }
        }
        let (value, _) = formula_heuristic_value(
            pg,
            predicates,
            formula,
            step_id,
            Some((ctx, &plan.bindings)),
        );
        if cache.is_empty() {
            cache.resize_with(256, || None);
        }
        cache[slot] = Some(GroundLiteralValue {
            formula: Rc::downgrade(formula),
            value,
        });
        return (value, value);
    }
    formula_value(pg, predicates, ctx, plan, formula, step_id, reuse)
}

/// The reuse-aware formula value used by `Heuristic::plan_rank`. When `reuse`
/// is set, a non-static literal that an existing ordered-before step already
/// achieves is valued at zero cost / unit work.
#[allow(clippy::too_many_arguments)]
pub fn formula_value(
    pg: &PlanningGraph,
    predicates: &PredicateTable,
    ctx: &TypeContext,
    plan: &Plan,
    formula: &Formula,
    step_id: usize,
    reuse: bool,
) -> (HeuristicValue, HeuristicValue) {
    let bindings = plan.bindings.clone();
    if reuse {
        match formula {
            Formula::Atom(_) | Formula::Negation(_) => {
                let literal = match formula {
                    Formula::Atom(a) => LiteralRef::Atom(a),
                    Formula::Negation(a) => LiteralRef::Negation(a),
                    _ => unreachable!(),
                };
                // when == AT_START for all classical open conditions.
                if let Some(v) = reuse_literal(predicates, ctx, plan, literal, step_id) {
                    return v;
                }
                // Fall through to the planning-graph value.
            }
            Formula::Disjunction(ds) => {
                let mut h = HeuristicValue::INFINITE;
                let mut hs = HeuristicValue::INFINITE;
                for f in ds {
                    let (hi, hsi) = formula_value(pg, predicates, ctx, plan, f, step_id, true);
                    h = hv_min(h, hi);
                    hs = hv_min(hs, hsi);
                }
                return (h, hs);
            }
            Formula::Conjunction(cs) => {
                let mut h = HeuristicValue::ZERO;
                let mut hs = HeuristicValue::ZERO;
                for f in cs {
                    let (hi, hsi) = formula_value(pg, predicates, ctx, plan, f, step_id, true);
                    h.add_assign(&hi);
                    hs.add_assign(&hsi);
                }
                return (h, hs);
            }
            Formula::Exists { body, .. } => {
                return formula_value(pg, predicates, ctx, plan, body, step_id, true);
            }
            Formula::Forall { body, .. } => {
                return formula_value(pg, predicates, ctx, plan, body, step_id, true);
            }
            // Equality/Inequality/True/False: fall through to plain value.
            _ => {
                return formula_heuristic_value(
                    pg,
                    predicates,
                    formula,
                    step_id,
                    Some((ctx, &bindings)),
                );
            }
        }
    }
    formula_heuristic_value(pg, predicates, formula, step_id, Some((ctx, &bindings)))
}

impl PlanningGraph {
    /// Extract a delete-relaxed plan for the open conditions, returning the
    /// number of actions not already committed (Relax / RePOP; Nguyen &
    /// Kambhampati, 2001). Return `None` for an unreachable open condition.
    ///
    /// Process highest-cost subgoals first and regress through cheapest achievers.
    /// Initial facts and, when `reuse` is set, committed-step effects are free.
    /// Negative subgoals are free as a relaxation.
    pub fn relaxed_plan_size(
        &self,
        search_ctx: &crate::search::SearchContext,
        plan: &Plan,
        reuse: bool,
    ) -> Option<f32> {
        let chosen = self.extract_relaxed_plan(search_ctx, plan, reuse)?;
        Some(
            chosen
                .into_iter()
                .map(|index| search_ctx.action_cost(&self.actions[index]) as f32)
                .sum(),
        )
    }

    fn extract_relaxed_plan(
        &self,
        search_ctx: &crate::search::SearchContext,
        plan: &Plan,
        reuse: bool,
    ) -> Option<FastSet<usize>> {
        let ctx = search_ctx.type_ctx();
        let bindings = plan.bindings.clone();
        let mut chosen: FastSet<usize> = FastSet::default();
        let mut achieved: FastSet<Atom> = FastSet::default();
        let mut worklist: VecDeque<Atom> = VecDeque::new();

        // Seed the worklist with the open conditions' positive goal atoms.
        for oc in chain::iter(plan.open_conds()) {
            if let Some(g) = self.goal_atom(&oc.condition, oc.step_id, &ctx, &bindings) {
                worklist.push_back(g);
            }
        }

        while let Some(g) = worklist.pop_front() {
            if achieved.contains(&g) {
                continue;
            }
            // Free if already true in the initial state / static.
            if self.heuristic_value_atom(&g, 0, None).zero() {
                achieved.insert(g);
                continue;
            }
            // Reuse: an existing plan step already establishes it (RePOP reuse).
            if reuse && self.reusable_by_step(plan, &g) {
                achieved.insert(g);
                continue;
            }
            // No achiever: the subgoal is unreachable in the relaxed graph.
            let ai = self.cheapest_achiever(&g, search_ctx)?;
            achieved.insert(g);
            chosen.insert(ai);
            // Only the achiever actually picked has its preconditions cloned,
            // and only those not already established.
            for p in &self.action_pre_atoms[ai] {
                if !achieved.contains(p) {
                    worklist.push_back(p.clone());
                }
            }
        }
        Some(chosen)
    }

    /// Resolves a (possibly lifted) atomic open condition to the cheapest ground
    /// goal atom under the planning graph. Returns `None` for non-atomic
    /// conditions (negations / (in)equalities / disjunctions are treated as free).
    fn goal_atom(
        &self,
        condition: &Rc<Formula>,
        step_id: usize,
        ctx: &TypeContext,
        bindings: &Bindings,
    ) -> Option<Atom> {
        let atom = match condition.as_ref() {
            Formula::Atom(a) => a,
            _ => return None,
        };
        // Resolve each term through the bindings.
        let resolved: Vec<crate::terms::Term> = atom
            .terms
            .iter()
            .map(|&t| bindings.binding(t, step_id))
            .collect();
        if resolved.iter().all(|t| t.object()) {
            return Some(Atom {
                predicate: atom.predicate,
                terms: resolved,
            });
        }
        // Lifted: pick the cheapest reachable ground atom that unifies.
        let mut best: Option<(Atom, f32)> = None;
        let mut pattern = bindings.resolve_pattern(ctx, &atom.terms, step_id);
        self.for_each_match(
            Relation::Positive,
            atom.predicate,
            ctx,
            &mut pattern,
            |candidate| unifies(ctx, bindings, atom, step_id, candidate),
            |candidate| {
                let cost = self.heuristic_value_atom(candidate, 0, None).add_cost();
                if best.as_ref().is_none_or(|(_, best_cost)| cost < *best_cost) {
                    best = Some((candidate.clone(), cost));
                }
                true
            },
        );
        best.map(|(a, _)| a)
    }

    /// Collects each action's positive precondition atoms once, so extraction
    /// can read them instead of rebuilding them per candidate.
    fn cache_precondition_atoms(&mut self) {
        self.action_pre_atoms = self
            .actions
            .iter()
            .map(|action| positive_precondition_atoms(&action.precondition))
            .collect();
    }

    /// The index of the cheapest achiever of a ground goal atom: the action
    /// minimising the additive cost of its positive preconditions. `None` if no
    /// reachable achiever exists. Read the chosen action's preconditions back
    /// from [`PlanningGraph::action_pre_atoms`].
    fn cheapest_achiever(
        &self,
        g: &Atom,
        search_ctx: &crate::search::SearchContext,
    ) -> Option<usize> {
        let mut best: Option<(usize, f32)> = None;
        for &(ai, ei) in self.pos_achievers.get(&g.predicate).into_iter().flatten() {
            let action = &self.actions[ai];
            // This ground effect must produce exactly `g`.
            if action.effects[ei].literal.atom() != g {
                continue;
            }
            let mut cost = search_ctx.action_cost(action) as f32;
            let mut reachable = true;
            for p in &self.action_pre_atoms[ai] {
                let c = self.heuristic_value_atom(p, 0, None).add_cost();
                if c.is_infinite() {
                    reachable = false;
                    break;
                }
                cost += c;
            }
            if !reachable {
                continue;
            }
            if best.as_ref().is_none_or(|(_, bc)| cost < *bc) {
                best = Some((ai, cost));
            }
        }
        best.map(|(ai, _)| ai)
    }

    /// Whether some existing non-synthetic plan step has a positive effect that
    /// produces the ground atom `g` (RePOP-style reuse).
    fn reusable_by_step(&self, plan: &Plan, g: &Atom) -> bool {
        for step in chain::iter(&plan.steps) {
            if step.action.synthetic() {
                continue;
            }
            for effect in &step.action.effects {
                if let Literal::Atom(a) = &effect.literal {
                    if a == g {
                        return true;
                    }
                }
            }
        }
        false
    }
}

/// Collects the positive (atomic) conjuncts of a precondition formula as ground
/// atoms. Negative literals and (in)equalities are dropped (relaxed away).
fn positive_precondition_atoms(f: &Rc<Formula>) -> Vec<Atom> {
    fn go(f: &Rc<Formula>, out: &mut Vec<Atom>) {
        match f.as_ref() {
            Formula::Atom(a) => out.push(a.clone()),
            Formula::Conjunction(cs) => {
                for c in cs {
                    go(c, out);
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    go(f, &mut out);
    out
}

/// The reuse case for a literal: if a non-static literal is achieved by the
/// effect of some existing step possibly ordered before `step_id`, its value is
/// zero cost / unit work. Returns `None` if no such reusing step exists (the
/// caller then falls back to the graph value).
fn reuse_literal(
    predicates: &PredicateTable,
    ctx: &TypeContext,
    plan: &Plan,
    literal: LiteralRef<'_>,
    step_id: usize,
) -> Option<(HeuristicValue, HeuristicValue)> {
    use crate::orderings::StepTime;
    let gt = StepTime::AtStart; // start_time(AT_START)
    if predicates.is_static(literal.atom().predicate) {
        return None;
    }
    for sc in chain::iter(&plan.steps) {
        let step = sc;
        if step.id != INIT_ID
            && plan
                .orderings
                .possibly_before(step.id, StepTime::AtStart, step_id, gt)
        {
            for e in step.action.effects.iter() {
                let et = StepTime::AtEnd; // end_time(e) for classical AT_END
                if plan.orderings.possibly_before(step.id, et, step_id, gt) {
                    // typeid match: positive vs positive, negative vs negative.
                    if effect_same_sign(literal, e) {
                        let elit = (&e.literal).into();
                        if plan
                            .bindings
                            .unify_ref(ctx, literal, step_id, elit, step.id)
                        {
                            // when == AT_START (!= AT_END): hs = ZERO_COST_UNIT_WORK.
                            return Some((
                                HeuristicValue::ZERO_COST_UNIT_WORK,
                                HeuristicValue::ZERO_COST_UNIT_WORK,
                            ));
                        }
                    }
                }
            }
        }
    }
    None
}

fn effect_same_sign(literal: LiteralRef<'_>, effect: &Effect) -> bool {
    literal.negative() == effect.literal.negative()
}

fn binding_consistent(
    ctx: &TypeContext,
    bindings: &Bindings,
    formula: &Formula,
    step_id: usize,
) -> bool {
    use crate::terms::Term;
    let (left, left_id, right, right_id, is_eq) = match formula {
        Formula::Equality {
            left,
            left_id,
            right,
            right_id,
        } => (*left, *left_id, *right, *right_id, true),
        Formula::Inequality {
            left,
            left_id,
            right,
            right_id,
        } => (*left, *left_id, *right, *right_id, false),
        _ => return true,
    };
    let lid = left_id.unwrap_or(step_id);
    let rid = right_id.unwrap_or(step_id);
    let lb = bindings.binding(left, lid);
    let rb = bindings.binding(right, rid);
    match (lb, rb) {
        // Both resolved to constants: decide directly.
        (Term::Object(a), Term::Object(b)) => {
            if is_eq {
                a == b
            } else {
                a != b
            }
        }
        // At least one variable: check domain overlap. For equality, the value
        // must be jointly achievable; for inequality, it is satisfiable unless
        // both are pinned to the same single constant (handled above).
        _ => {
            if is_eq {
                let dl = term_domain(ctx, bindings, left, lid);
                let dr = term_domain(ctx, bindings, right, rid);
                dl.iter().any(|o| dr.contains(o))
            } else {
                true
            }
        }
    }
}

fn term_domain(
    ctx: &TypeContext,
    bindings: &Bindings,
    term: crate::terms::Term,
    step_id: usize,
) -> std::collections::BTreeSet<crate::terms::Object> {
    use crate::terms::Term;
    match term {
        Term::Object(o) => {
            let mut s = std::collections::BTreeSet::new();
            s.insert(o);
            s
        }
        Term::Variable(v) => bindings.domain(ctx, v, step_id),
    }
}

/// Collects the positive atomic conjuncts of a precondition reachable through
/// nested conjunctions: the join queries driving schema instantiation.
fn collect_join_atoms<'a>(f: &'a Formula, out: &mut Vec<&'a Atom>) {
    match f {
        Formula::Atom(a) => out.push(a),
        Formula::Conjunction(cs) => {
            for c in cs {
                collect_join_atoms(c, out);
            }
        }
        _ => {}
    }
}

struct ParameterComponent {
    columns: Vec<usize>,
    params: Vec<Variable>,
    precondition: Rc<Formula>,
}

/// Partition a simple conjunction by parameter co-occurrence. Every literal
/// (including negative literals and equalities) stays wholly within one part.
/// The conjunction's reachable relation is therefore the exact product of the
/// parts' relations. Unsupported formulas retain the original full constructor.
fn parameter_components(schema: &ActionSchema) -> Option<Vec<ParameterComponent>> {
    let arity = schema.parameters.len();
    if !(2..=8).contains(&arity) {
        return None;
    }
    fn conjuncts(f: &Rc<Formula>, out: &mut Vec<Rc<Formula>>) -> Option<()> {
        match f.as_ref() {
            Formula::Conjunction(cs) => {
                for c in cs {
                    conjuncts(c, out)?;
                }
            }
            Formula::True
            | Formula::False
            | Formula::Atom(_)
            | Formula::Negation(_)
            | Formula::Equality { .. }
            | Formula::Inequality { .. } => out.push(f.clone()),
            _ => return None,
        }
        Some(())
    }
    fn root(parent: &[usize], mut i: usize) -> usize {
        while parent[i] != i {
            i = parent[i];
        }
        i
    }
    let mut clauses = Vec::new();
    conjuncts(&schema.precondition, &mut clauses)?;
    let mut parent: Vec<_> = (0..arity).collect();
    let mut positions = Vec::new();
    for clause in &clauses {
        let terms: Vec<_> = match clause.as_ref() {
            Formula::Atom(a) | Formula::Negation(a) => a.terms.clone(),
            Formula::Equality { left, right, .. } | Formula::Inequality { left, right, .. } => {
                vec![*left, *right]
            }
            _ => Vec::new(),
        };
        let mut columns = Vec::new();
        for term in terms {
            if let Term::Variable(v) = term {
                columns.push(schema.parameters.iter().position(|&p| p == v)?);
            }
        }
        if let Some(&first) = columns.first() {
            for &other in &columns[1..] {
                let a = root(&parent, first);
                let b = root(&parent, other);
                parent[b] = a;
            }
        }
        positions.push(columns);
    }
    let mut roots = Vec::new();
    let mut components: Vec<ParameterComponent> = Vec::new();
    let mut group_of = vec![0; arity];
    for (i, &var) in schema.parameters.iter().enumerate() {
        let r = root(&parent, i);
        let group = roots.iter().position(|&p| p == r).unwrap_or_else(|| {
            roots.push(r);
            components.push(ParameterComponent {
                columns: Vec::new(),
                params: Vec::new(),
                precondition: Rc::new(Formula::True),
            });
            roots.len() - 1
        });
        group_of[i] = group;
        components[group].columns.push(i);
        components[group].params.push(var);
    }
    if components.len() < 2 {
        return None;
    }
    let mut grouped_clauses = vec![Vec::new(); components.len()];
    for (clause, columns) in clauses.into_iter().zip(positions) {
        // Parameter-free requirements constrain the entire action. Evaluate
        // them in the first group; false makes that group (and product) empty.
        let group = columns.first().map_or(0, |&i| group_of[i]);
        grouped_clauses[group].push(clause);
    }
    for (part, clauses) in components.iter_mut().zip(grouped_clauses) {
        part.precondition = Formula::conjoin_all(clauses);
    }
    Some(components)
}

/// Backtracking join enumerating every parameter tuple of a schema whose
/// positive precondition conjuncts all match currently-reachable ground atoms.
/// Tuples skipped by the join are exactly those with an unreachable positive
/// conjunct, whose precondition value is infinite — the per-tuple processing
/// discards them anyway — so replacing the Cartesian type-domain enumeration
/// with this join leaves the resulting planning graph unchanged while making
/// instantiation proportional to the number of matches.
/// Called once per parameter tuple the join yields, with the substitution it
/// binds and the tuple itself.
type TupleVisitor<'a> = dyn FnMut(&[Option<Object>], &[Object]) + 'a;

struct JoinEnum<'a> {
    /// Types of every variable in the schema's scope, indexed by variable
    /// index. Covers schema parameters and quantified-effect variables alike.
    var_types: &'a [Type],
    /// The variables to enumerate: a schema's parameters, or one universally
    /// quantified effect's own parameters.
    params: &'a [Variable],
    /// Positive conjuncts of the formula being joined -- a schema's
    /// precondition, or a conditional effect's guard.
    join: Vec<&'a Atom>,
    used: Vec<bool>,
    /// Currently-reachable ground atoms, by predicate, with their indexes.
    atoms_by_pred: &'a [Option<JoinRelation<'a>>],
    /// Type-compatible objects per parameter type (for the membership check on
    /// join-bound objects, and for enumerating join-unconstrained parameters).
    type_domains: &'a FastMap<Type, Vec<Object>>,
    type_sets: &'a FastMap<Type, FastSet<Object>>,
    /// Dense substitution indexed by `Variable.0`: schema variable indices are
    /// small and contiguous, so an array beats a hash map for the per-candidate
    /// read/write this join does at every step.
    subst: Vec<Option<Object>>,
    /// Shared LIFO stack of variables newly bound by the in-progress
    /// `match_candidate` calls, one contiguous run per call (nested calls push
    /// and pop their own before returning, so it always nests correctly). A
    /// single growable buffer reused across every candidate probed, instead of
    /// a fresh `Vec` per call -- this join tries many candidates that fail
    /// after binding one or two variables.
    bound_stack: Vec<Variable>,
}

impl<'a> JoinEnum<'a> {
    fn new(
        schema: &'a ActionSchema,
        atoms_by_pred: &'a [Option<JoinRelation<'a>>],
        type_domains: &'a FastMap<Type, Vec<Object>>,
        type_sets: &'a FastMap<Type, FastSet<Object>>,
    ) -> Self {
        JoinEnum::over(
            &schema.var_types,
            &schema.parameters,
            &schema.precondition,
            atoms_by_pred,
            type_domains,
            type_sets,
        )
    }

    /// Enumerates `params` against the positive conjuncts of `join_source`: a
    /// schema's parameters against its precondition, or (with
    /// [`JoinEnum::seed`]) a quantified effect's variables against its guard.
    fn over(
        var_types: &'a [Type],
        params: &'a [Variable],
        join_source: &'a Formula,
        atoms_by_pred: &'a [Option<JoinRelation<'a>>],
        type_domains: &'a FastMap<Type, Vec<Object>>,
        type_sets: &'a FastMap<Type, FastSet<Object>>,
    ) -> Self {
        let mut join = Vec::new();
        collect_join_atoms(join_source, &mut join);
        let used = vec![false; join.len()];
        JoinEnum {
            var_types,
            params,
            join,
            used,
            atoms_by_pred,
            type_domains,
            type_sets,
            subst: vec![None; var_types.len()],
            bound_stack: Vec::new(),
        }
    }

    /// Pre-binds variables fixed by an enclosing scope. `subst` is always the
    /// same schema's dense substitution, so it's exactly as long as `self.subst`.
    fn seed(&mut self, subst: &[Option<Object>]) {
        self.subst.copy_from_slice(subst);
    }

    /// The declared type of a variable in the schema's scope.
    fn var_type(&self, v: Variable) -> Type {
        self.var_types[v.0 as usize]
    }

    fn run(&mut self, visit: &mut TupleVisitor<'_>) {
        // Pick the unused join conjunct with the fewest unbound variables,
        // tie-broken by smallest candidate list.
        let mut pick: Option<(usize, (usize, usize))> = None;
        for (i, ja) in self.join.iter().enumerate() {
            if self.used[i] {
                continue;
            }
            let unbound = ja
                .terms
                .iter()
                .filter(|t| matches!(t, Term::Variable(v) if self.subst[v.0 as usize].is_none()))
                .count();
            let cands = self
                .atoms_by_pred
                .get(ja.predicate.0 as usize)
                .and_then(|r| r.as_ref())
                .map_or(0, |relation| relation.atoms.len());
            let key = (unbound, cands);
            if pick.is_none_or(|(_, k)| key < k) {
                pick = Some((i, key));
            }
        }
        let Some((i, _)) = pick else {
            // All conjuncts matched: enumerate any remaining unbound
            // parameters over their type domains, then emit the tuple.
            self.enumerate_rest(0, visit);
            return;
        };
        self.used[i] = true;
        let ja: &'a Atom = self.join[i];
        // `atoms_by_pred` outlives `self`, so copying the reference out lets the
        // candidate loop borrow the relation across the recursive call instead
        // of cloning it at every join step.
        let relations = self.atoms_by_pred;
        if let Some(relation) = relations
            .get(ja.predicate.0 as usize)
            .and_then(|r| r.as_ref())
        {
            // Probe the index with the conjunct's constants plus the variables
            // the partial substitution has already bound: the deeper the join
            // recursion, the more selective the probe. Positions still free stay
            // open and are matched candidate by candidate.
            let bound = ja.terms.iter().enumerate().filter_map(|(position, term)| {
                let object = match term {
                    Term::Object(object) => *object,
                    Term::Variable(variable) => self.subst[variable.0 as usize]?,
                };
                Some((position, object))
            });
            match relation.index.candidates(bound) {
                Some(candidates) => {
                    for &position in candidates {
                        self.match_candidate(ja, relation.atoms[position as usize], visit);
                    }
                }
                None => {
                    for &candidate in &relation.atoms {
                        self.match_candidate(ja, candidate, visit);
                    }
                }
            }
        }
        self.used[i] = false;
    }

    /// Matches one join conjunct against a ground candidate under the partial
    /// substitution, recursing when it unifies and undoing its bindings after.
    fn match_candidate(
        &mut self,
        conjunct: &'a Atom,
        candidate: &'a Atom,
        visit: &mut TupleVisitor<'_>,
    ) {
        let mark = self.bound_stack.len();
        let mut ok = true;
        for (t, gt) in conjunct.terms.iter().zip(candidate.terms.iter()) {
            let Term::Object(o) = gt else {
                ok = false;
                break;
            };
            match t {
                Term::Object(p) => {
                    if p != o {
                        ok = false;
                        break;
                    }
                }
                Term::Variable(v) => match self.subst[v.0 as usize] {
                    Some(b) => {
                        if b != *o {
                            ok = false;
                            break;
                        }
                    }
                    None => {
                        // The Cartesian enumeration only ever tried objects
                        // from the parameter's type domain.
                        if !self.type_sets[&self.var_type(*v)].contains(o) {
                            for &v in &self.bound_stack[mark..] {
                                self.subst[v.0 as usize] = None;
                            }
                            self.bound_stack.truncate(mark);
                            return;
                        }
                        self.subst[v.0 as usize] = Some(*o);
                        self.bound_stack.push(*v);
                    }
                },
            }
        }
        if ok {
            self.run(visit);
        }
        for &v in &self.bound_stack[mark..] {
            self.subst[v.0 as usize] = None;
        }
        self.bound_stack.truncate(mark);
    }

    /// Enumerates parameters not bound by any join conjunct over their type
    /// domains, then emits the complete tuple.
    fn enumerate_rest(&mut self, from: usize, visit: &mut TupleVisitor<'_>) {
        let params = self.params;
        let mut k = from;
        while k < params.len() && self.subst[params[k].0 as usize].is_some() {
            k += 1;
        }
        if k == params.len() {
            let tuple: Vec<Object> = params
                .iter()
                .map(|p| self.subst[p.0 as usize].expect("param bound by join or enumeration"))
                .collect();
            visit(&self.subst, &tuple);
            return;
        }
        let v = params[k];
        let ty = self.var_type(v);
        let domains = self.type_domains;
        for &obj in &domains[&ty] {
            self.subst[v.0 as usize] = Some(obj);
            self.enumerate_rest(k + 1, visit);
        }
        self.subst[v.0 as usize] = None;
    }
}

/// One predicate's currently-reachable atoms, with the positional index the
/// join probes with the variables its partial substitution has already bound.
struct JoinRelation<'a> {
    atoms: Vec<&'a Atom>,
    index: AtomIndex,
}

/// Groups the currently-reachable atoms by predicate for the join, indexing
/// each relation. Dense by predicate id (small and contiguous, like
/// `Variable`/`Object`), so the join's per-conjunct relation lookup is an
/// array index instead of a hash lookup.
fn atoms_by_predicate(
    atom_values: &FastMap<Atom, HeuristicValue>,
    num_predicates: usize,
) -> Vec<Option<JoinRelation<'_>>> {
    let mut grouped: Vec<Vec<&Atom>> = vec![Vec::new(); num_predicates];
    for atom in atom_values.keys() {
        grouped[atom.predicate.0 as usize].push(atom);
    }
    grouped
        .into_iter()
        .map(|atoms| {
            if atoms.is_empty() {
                return None;
            }
            let index = AtomIndex::build(atoms.iter().copied());
            Some(JoinRelation { atoms, index })
        })
        .collect()
}

/// A schema formula evaluated repeatedly under complete tuple substitutions.
/// Quantifiers retain the existing expansion, simplification and budget rules.
struct TupleFormula {
    formula: Rc<Formula>,
    quantified: bool,
}

impl TupleFormula {
    fn new(formula: &Rc<Formula>) -> Self {
        // An empty binder also needs expansion. Check the formula's structure
        // rather than relying only on the list of quantified variables.
        fn has_quantifier(f: &Formula) -> bool {
            match f {
                Formula::Exists { .. } | Formula::Forall { .. } => true,
                Formula::Conjunction(fs) | Formula::Disjunction(fs) => {
                    fs.iter().any(|f| has_quantifier(f))
                }
                _ => false,
            }
        }
        let quantified = has_quantifier(formula);
        Self {
            formula: if quantified {
                formula.clone()
            } else {
                // Substitution cannot simplify an atom or (in)equality. The
                // constructor's flattening and True/False simplification are
                // therefore independent of the tuple and can happen once.
                instantiate_formula(formula, &[])
            },
            quantified,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn value(
        &self,
        subst: &[Option<Object>],
        scratch: &mut Atom,
        pg: &PlanningGraph,
        predicates: &PredicateTable,
        var_types: &[Type],
        type_domains: &FastMap<Type, Vec<Object>>,
    ) -> HeuristicValue {
        if self.quantified {
            let ground = instantiate_formula_expanded(
                &self.formula,
                &mut subst.to_vec(),
                var_types,
                type_domains,
            );
            return pg.ground_formula_value(predicates, &ground).0;
        }
        fn evaluate(
            f: &Formula,
            subst: &[Option<Object>],
            scratch: &mut Atom,
            pg: &PlanningGraph,
        ) -> HeuristicValue {
            match f {
                Formula::Atom(a) => {
                    substitute_atom(a, subst, scratch);
                    pg.heuristic_value_atom(scratch, 0, None)
                }
                Formula::Negation(a) => {
                    substitute_atom(a, subst, scratch);
                    pg.heuristic_value_negation(scratch, 0, None)
                }
                Formula::Conjunction(fs) => {
                    let mut h = HeuristicValue::ZERO;
                    for f in fs {
                        if h.infinite() {
                            break;
                        }
                        h.add_assign(&evaluate(f, subst, scratch, pg));
                    }
                    h
                }
                Formula::Disjunction(fs) => {
                    let mut h = HeuristicValue::INFINITE;
                    for f in fs {
                        if h.zero() {
                            break;
                        }
                        h = hv_min(h, evaluate(f, subst, scratch, pg));
                    }
                    h
                }
                // Match ground_formula_value: tuple consistency is checked
                // separately, and constants/(in)equalities have zero value.
                Formula::True
                | Formula::False
                | Formula::Equality { .. }
                | Formula::Inequality { .. } => HeuristicValue::ZERO,
                Formula::Exists { .. } | Formula::Forall { .. } => unreachable!(),
            }
        }
        evaluate(&self.formula, subst, scratch, pg)
    }
}

struct SchemaFormulas {
    precondition: TupleFormula,
    conditions: Vec<TupleFormula>,
}

impl SchemaFormulas {
    fn new(schema: &ActionSchema) -> Self {
        Self {
            precondition: TupleFormula::new(&schema.precondition),
            conditions: schema
                .effects
                .iter()
                .map(|e| TupleFormula::new(&e.condition))
                .collect(),
        }
    }
}

/// Reuse the terms buffer for transient graph lookups. Only an effect that
/// improves a value needs an owned copy for insertion into the next layer.
fn substitute_atom(atom: &Atom, subst: &[Option<Object>], scratch: &mut Atom) {
    scratch.predicate = atom.predicate;
    scratch.terms.clear();
    scratch
        .terms
        .extend(atom.terms.iter().map(|&t| resolve(t, subst)));
}

/// Per-tuple processing of `apply_schema_tuples`: updates `new_atom_values` /
/// `new_negation_values` with the cost of each reachable effect of a
/// statically-consistent tuple whose precondition has a finite value in `pg`.
#[allow(clippy::too_many_arguments)]
fn apply_schema_tuple(
    schema: &ActionSchema,
    action_cost: usize,
    subst: &[Option<Object>],
    formulas: &SchemaFormulas,
    scratch: &mut Atom,
    pg: &PlanningGraph,
    predicates: &PredicateTable,
    atoms_by_pred: &[Option<JoinRelation<'_>>],
    type_domains: &FastMap<Type, Vec<Object>>,
    type_sets: &FastMap<Type, FastSet<Object>>,
    new_atom_values: &mut FastMap<Atom, HeuristicValue>,
    new_negation_values: &mut FastMap<Atom, HeuristicValue>,
    changed: &mut bool,
) {
    if !precondition_consistent(&schema.precondition, subst) {
        return;
    }

    let pre_value = formulas.precondition.value(
        subst,
        scratch,
        pg,
        predicates,
        &schema.var_types,
        type_domains,
    );
    if pre_value.infinite() {
        return;
    }

    for (effect, condition) in schema.effects.iter().zip(&formulas.conditions) {
        if effect.parameters.is_empty() {
            apply_effect_tuple(
                effect,
                action_cost,
                subst,
                condition,
                scratch,
                &pre_value,
                pg,
                predicates,
                &schema.var_types,
                type_domains,
                new_atom_values,
                new_negation_values,
                changed,
            );
            continue;
        }
        // A quantified effect: join its guard for its own variables too, seeded
        // with the schema tuple's substitution.
        let mut je = JoinEnum::over(
            &schema.var_types,
            &effect.parameters,
            &effect.condition,
            atoms_by_pred,
            type_domains,
            type_sets,
        );
        je.seed(subst);
        je.run(&mut |effect_subst, _tuple| {
            apply_effect_tuple(
                effect,
                action_cost,
                effect_subst,
                condition,
                scratch,
                &pre_value,
                pg,
                predicates,
                &schema.var_types,
                type_domains,
                new_atom_values,
                new_negation_values,
                changed,
            );
        });
    }
}

/// Applies one effect of one fully-substituted schema tuple to the graph.
/// `subst` binds the schema's parameters and, for a quantified effect, its own
/// variables too.
#[allow(clippy::too_many_arguments)]
fn apply_effect_tuple(
    effect: &Effect,
    action_cost: usize,
    subst: &[Option<Object>],
    condition: &TupleFormula,
    scratch: &mut Atom,
    pre_value: &HeuristicValue,
    pg: &PlanningGraph,
    predicates: &PredicateTable,
    var_types: &[Type],
    type_domains: &FastMap<Type, Vec<Object>>,
    new_atom_values: &mut FastMap<Atom, HeuristicValue>,
    new_negation_values: &mut FastMap<Atom, HeuristicValue>,
    changed: &mut bool,
) {
    let mut cond_value = condition.value(subst, scratch, pg, predicates, var_types, type_domains);
    if cond_value.infinite() {
        return;
    }
    cond_value.add_assign(pre_value);
    cond_value.increase_makespan(THRESHOLD);
    cond_value.increase_cost(action_cost as f32);

    substitute_atom(effect.literal.atom(), subst, scratch);
    // A quantified variable the join left unbound cannot name a ground atom.
    if !scratch.ground() {
        return;
    }
    let atom = &*scratch;

    match &effect.literal {
        Literal::Atom(_) => {
            let existing = new_atom_values
                .get(atom)
                .or_else(|| pg.atom_values.get(atom))
                .copied();
            let mut new_value = cond_value;
            new_value.increment_work();
            match existing {
                None => {
                    new_atom_values.insert(atom.clone(), new_value);
                    *changed = true;
                }
                Some(old_value) => {
                    let merged = hv_min(new_value, old_value);
                    if merged != old_value {
                        new_atom_values.insert(atom.clone(), merged);
                        *changed = true;
                    }
                }
            }
        }
        Literal::Negation(_) => {
            let existing = new_negation_values
                .get(atom)
                .or_else(|| pg.negation_values.get(atom))
                .copied();
            match existing {
                None => {
                    // A negation is free unless the atom starts true.
                    if pg.init_atoms.contains(atom) {
                        let mut new_value = cond_value;
                        new_value.increment_work();
                        new_negation_values.insert(atom.clone(), new_value);
                        *changed = true;
                    }
                }
                Some(old_value) => {
                    let mut new_value = cond_value;
                    new_value.increment_work();
                    let merged = hv_min(new_value, old_value);
                    if merged != old_value {
                        new_negation_values.insert(atom.clone(), merged);
                        *changed = true;
                    }
                }
            }
        }
    }
}

/// Per-tuple processing of `collect_reachable`: appends the ground
/// `StepAction` for a statically-consistent tuple whose precondition is
/// reachable at convergence. Only reachable actions need be stored for
/// relaxed-plan extraction.
fn collect_reachable_tuple(
    schema: &ActionSchema,
    subst: &[Option<Object>],
    tuple: &[Object],
    pg: &PlanningGraph,
    predicates: &PredicateTable,
    type_domains: &FastMap<Type, Vec<Object>>,
    out: &mut Vec<Rc<StepAction>>,
) {
    if !precondition_consistent(&schema.precondition, subst) {
        return;
    }
    let ground_pre = instantiate_formula(&schema.precondition, subst);
    // Reachability is decided on the quantifier-expanded precondition, but the
    // action keeps the compact one: expanding every binder into the stored
    // schema would bloat each ground action for no gain downstream.
    let mut expanded = subst.to_vec();
    let reachability_pre = instantiate_formula_expanded(
        &schema.precondition,
        &mut expanded,
        &schema.var_types,
        type_domains,
    );
    let (pre_value, _) = pg.ground_formula_value(predicates, &reachability_pre);
    if pre_value.infinite() {
        return;
    }
    let effects: Vec<Rc<Effect>> = schema
        .effects
        .iter()
        .map(|e| Rc::new(instantiate_effect(e, subst)))
        .collect();
    out.push(Rc::new(StepAction {
        name: schema.name.clone(),
        parameters: Vec::new(),
        arguments: tuple.to_vec(),
        precondition: ground_pre,
        effects,
        cost: schema.cost,
        var_types: Vec::new(),
    }));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heuristics::{FlawSelectionOrder, Heuristic};
    use crate::params::Parameters;
    use crate::parser::{lower_domain, lower_problem, read_pddl, ParsedUnit};
    use crate::search::{plan, Outcome, SearchContext};
    use std::fs;

    #[test]
    fn bound_pattern_probes_reuse_storage_and_preserve_negative_values() {
        use crate::bindings::Binding;

        let ParsedUnit::Domain(d) = read_pddl(
            "(define (domain probes) (:requirements :strips :negative-preconditions)
             (:predicates (p ?x) (q ?x ?y) (flag))
             (:action change :parameters (?x ?y) :precondition (and)
              :effect (and (p ?x) (not (p ?y)) (q ?x ?y))))",
        )
        .unwrap() else {
            unreachable!()
        };
        let domain = lower_domain(&d).unwrap();
        let ParsedUnit::Problem(p) = read_pddl(
            "(define (problem p) (:domain probes) (:objects a b)
             (:init (p a) (q b a) (flag)) (:goal (q a b)))",
        )
        .unwrap() else {
            unreachable!()
        };
        let problem = lower_problem(&p, &domain).unwrap();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let pg = ctx.planning_graph();
        let types = ctx.type_ctx();
        let empty = Bindings::empty();
        for _ in 0..2 {
            for (name, objects) in [
                ("q", vec!["a", "b"]),
                ("p", vec!["a"]),
                ("flag", vec![]),
                ("p", vec!["b"]),
                ("q", vec!["b", "a"]),
                ("q", vec!["b", "b"]),
            ] {
                let ground = Atom {
                    predicate: domain.predicates.find_predicate(name).unwrap(),
                    terms: objects
                        .iter()
                        .map(|name| {
                            Term::Object(
                                problem
                                    .objects
                                    .find_object(Some(&domain.constants), name)
                                    .unwrap(),
                            )
                        })
                        .collect(),
                };
                let lifted = Atom {
                    predicate: ground.predicate,
                    terms: (0..objects.len())
                        .map(|i| Term::Variable(Variable(i as u32)))
                        .collect(),
                };
                let pins: Vec<_> = ground
                    .terms
                    .iter()
                    .enumerate()
                    .map(|(i, &term)| Binding::new(Variable(i as u32), 1, term, 0, true))
                    .collect();
                let bound = empty.add(&types, &pins, false).unwrap();
                let expected = (
                    pg.heuristic_value_atom(&ground, 0, Some((&types, &empty))),
                    pg.heuristic_value_negation(&ground, 0, Some((&types, &empty))),
                );
                let evaluate = || {
                    (
                        pg.heuristic_value_atom(&lifted, 1, Some((&types, &bound))),
                        pg.heuristic_value_negation(&lifted, 1, Some((&types, &bound))),
                    )
                };
                assert_eq!(evaluate(), expected); // Warm lookup indexes and the probe.
                let (actual, allocations) = crate::alloc_test::allocations_during(evaluate);
                assert_eq!(actual, expected);
                assert_eq!(allocations, 0);
            }
        }
        // An unusually large probe may allocate, but must release that buffer.
        let terms = vec![Term::Object(Object(0)); 257];
        let pattern = empty.resolve_pattern(&types, &terms, 0);
        assert_eq!(
            pg.ground_pattern_value(Predicate(u32::MAX), &pattern, false),
            HeuristicValue::INFINITE
        );
        assert_eq!(pg.ground_pattern_probe.borrow().terms.capacity(), 0);
    }

    #[test]
    fn pattern_value_cache_distinguishes_binding_constraints() {
        use crate::bindings::Binding;

        let ParsedUnit::Domain(d) = read_pddl(
            "(define (domain patterns) (:requirements :strips)
             (:predicates (p ?x ?y))
             (:action make :parameters (?x ?y) :precondition (and) :effect (p ?x ?y)))",
        )
        .unwrap() else {
            unreachable!()
        };
        let domain = lower_domain(&d).unwrap();
        let objects = (0..40)
            .map(|i| format!("o{i}"))
            .collect::<Vec<_>>()
            .join(" ");
        let ParsedUnit::Problem(p) = read_pddl(&format!(
            "(define (problem p) (:domain patterns) (:objects {objects})
             (:init (p o0 o0)) (:goal (p o1 o1)))"
        ))
        .unwrap() else {
            unreachable!()
        };
        let problem = lower_problem(&p, &domain).unwrap();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let pg = ctx.planning_graph();
        let types = ctx.type_ctx();
        let predicate = domain.predicates.find_predicate("p").unwrap();
        let o0 = problem
            .objects
            .find_object(Some(&domain.constants), "o0")
            .unwrap();
        let atom = Atom {
            predicate,
            terms: vec![Term::Variable(Variable(0)), Term::Variable(Variable(1))],
        };
        let empty = Bindings::empty();
        let unequal = empty
            .add(
                &types,
                &[Binding::new(
                    Variable(0),
                    1,
                    Term::Variable(Variable(1)),
                    1,
                    false,
                )],
                false,
            )
            .unwrap();
        let excluded = empty
            .add(
                &types,
                &[Binding::new(Variable(0), 1, Term::Object(o0), 0, false)],
                false,
            )
            .unwrap();
        let bound = empty
            .add(
                &types,
                &[Binding::new(Variable(0), 1, Term::Object(o0), 0, true)],
                false,
            )
            .unwrap();
        let equal = empty
            .add(
                &types,
                &[Binding::new(
                    Variable(0),
                    1,
                    Term::Variable(Variable(1)),
                    1,
                    true,
                )],
                false,
            )
            .unwrap();
        for _ in 0..3 {
            for (bindings, cost) in [
                (&empty, 0.0),
                (&unequal, 1.0),
                (&excluded, 1.0),
                (&bound, 0.0),
                (&equal, 0.0),
            ] {
                let mut pattern = bindings.resolve_pattern(&types, &atom.terms, 1);
                let mut expected = HeuristicValue::INFINITE;
                pg.for_each_match(
                    Relation::Positive,
                    predicate,
                    &types,
                    &mut pattern,
                    |candidate| unifies(&types, bindings, &atom, 1, candidate),
                    |candidate| {
                        expected = hv_min(expected, pg.heuristic_value_atom(candidate, 0, None));
                        !expected.zero()
                    },
                );
                assert_eq!(expected.add_cost(), cost);
                assert_eq!(
                    pg.heuristic_value_atom(&atom, 1, Some((&types, bindings))),
                    expected
                );
            }
        }
        assert_eq!(pg.positive_pattern_values.borrow().values.len(), 5);
    }

    #[test]
    fn cached_add_totals_match_fresh_evaluation_across_refinement_branches() {
        use crate::chain;
        use crate::plan::Plan;
        use crate::planning_graph::formula_value;

        // Threat repairs preserve ADD's inputs, while links, new steps and binding
        // restrictions change them. Traverse siblings as well as descendants, and
        // exercise all three totals so cost/work cannot be interchanged.
        for (domain_file, problem_file, ground_actions) in [
            (
                "examples/blocks-world-domain.pddl",
                "examples/sussman-anomaly.pddl",
            ),
            ("examples/gripper-domain.pddl", "examples/gripper-4.pddl"),
        ]
        .into_iter()
        .flat_map(|(domain, problem)| [(domain, problem, false), (domain, problem, true)])
        {
            let ParsedUnit::Domain(d) =
                read_pddl(&fs::read_to_string(domain_file).unwrap()).unwrap()
            else {
                unreachable!()
            };
            let domain = lower_domain(&d).unwrap();
            let ParsedUnit::Problem(p) =
                read_pddl(&fs::read_to_string(problem_file).unwrap()).unwrap()
            else {
                unreachable!()
            };
            let problem = lower_problem(&p, &domain).unwrap();
            let params = Parameters {
                ground_actions,
                heuristic: Heuristic::parse("ADD/ADD_COST/ADD_WORK").unwrap(),
                ..Parameters::default()
            };
            let ctx = SearchContext::new(&domain, &problem, &params);
            let pg = ctx.planning_graph();
            let mut plans =
                std::collections::VecDeque::from([Plan::make_initial_plan(&ctx).unwrap()]);
            for serial in 0..1000 {
                let Some(plan) = plans.pop_front() else { break };
                ctx.register_plan(&plan);
                plan.id.set(serial);
                let mut cost = 0.0f32;
                let mut work = 0i32;
                for oc in chain::iter(plan.open_conds()) {
                    let (v, _) = formula_value(
                        &pg,
                        &domain.predicates,
                        &ctx.type_ctx(),
                        &plan,
                        &oc.condition,
                        oc.step_id,
                        false,
                    );
                    cost += v.add_cost();
                    work = work.saturating_add(v.add_work());
                }
                let cost = if cost < i32::MAX as f32 {
                    cost
                } else {
                    f32::INFINITY
                };
                let work = if work < i32::MAX {
                    work as f32
                } else {
                    f32::INFINITY
                };
                let expected = vec![plan.cost() as f32 + cost, cost, work];
                assert_eq!(plan.rank(&ctx), expected);
                assert_eq!(plan.rank(&ctx), expected, "cached repeat");
                if !plan.complete() {
                    let mut children = Vec::new();
                    plan.refinements(&ctx, &mut children);
                    for child in children {
                        ctx.register_plan(&child);
                        child.rank(&ctx);
                        plans.push_back(child);
                    }
                    ctx.register_plan(&plan);
                    assert_eq!(plan.rank(&ctx), expected, "parent after siblings");
                }
            }
        }
    }

    fn shared_achiever_task() -> (crate::domain::Domain, crate::problem::Problem) {
        let ParsedUnit::Domain(parsed) = read_pddl(
            "(define (domain shared-achiever)
              (:requirements :strips :typing)
              (:types item)
              (:predicates (ready ?x - item) (p ?x - item) (q ?x - item))
              (:action finish :parameters (?x - item)
                :precondition (ready ?x)
                :effect (and (p ?x) (q ?x) (not (ready ?x)))))",
        )
        .unwrap() else {
            panic!("expected domain");
        };
        let domain = lower_domain(&parsed).unwrap();
        let ParsedUnit::Problem(parsed) = read_pddl(
            "(define (problem shared-achiever) (:domain shared-achiever)
              (:objects a b - item) (:init (ready a))
              (:goal (and (p a) (q a))))",
        )
        .unwrap() else {
            panic!("expected problem");
        };
        let problem = lower_problem(&parsed, &domain).unwrap();
        (domain, problem)
    }

    #[test]
    fn shared_ground_values_preserve_semantics_without_retaining_formulas() {
        use crate::bindings::Binding;
        use crate::plan::GOAL_ID;

        let (domain, problem) = shared_achiever_task();
        let params = Parameters {
            ground_actions: true,
            ..Parameters::default()
        };
        let ctx = SearchContext::new(&domain, &problem, &params);
        let pg = ctx.planning_graph();
        let plan = Plan::make_initial_plan(&ctx).unwrap();
        let types = ctx.type_ctx();
        let p = domain.predicates.find_predicate("p").unwrap();
        let ready = domain.predicates.find_predicate("ready").unwrap();
        let a = problem
            .objects
            .find_object(Some(&domain.constants), "a")
            .unwrap();
        let b = problem
            .objects
            .find_object(Some(&domain.constants), "b")
            .unwrap();
        // More live identities than cache slots, including initially true,
        // reachable, unreachable and initially false literals of both signs.
        let formulas: Vec<_> = (0..768)
            .map(|i| {
                let atom = Atom {
                    predicate: if i % 3 == 0 { ready } else { p },
                    terms: vec![Term::Object(if i % 2 == 0 { a } else { b })],
                };
                Rc::new(if i % 4 < 2 {
                    Formula::Atom(atom)
                } else {
                    Formula::Negation(atom)
                })
            })
            .collect();
        for _ in 0..2 {
            for formula in &formulas {
                for reuse in [false, true] {
                    let expected = formula_value(
                        &pg,
                        &domain.predicates,
                        &types,
                        &plan,
                        formula,
                        GOAL_ID,
                        reuse,
                    );
                    let evaluate = || {
                        shared_formula_value(
                            &pg,
                            &domain.predicates,
                            &types,
                            &plan,
                            formula,
                            GOAL_ID,
                            reuse,
                        )
                    };
                    assert_eq!(evaluate(), expected);
                    let (actual, allocations) = crate::alloc_test::allocations_during(evaluate);
                    assert_eq!(actual, expected);
                    assert_eq!(allocations, 0);
                }
            }
        }
        assert_eq!(pg.ground_literal_values.borrow().len(), 256);
        let weak = Rc::downgrade(formulas.last().unwrap());
        drop(formulas);
        assert!(weak.upgrade().is_none());

        // A formula that still contains variables must keep consulting the
        // current binding snapshot, even when its identity is unchanged.
        let lifted = Rc::new(Formula::Atom(Atom {
            predicate: p,
            terms: vec![Term::Variable(Variable(0))],
        }));
        for object in [a, b, a] {
            let bindings = plan
                .bindings
                .add(
                    &types,
                    &[Binding::new(Variable(0), 1, Term::Object(object), 0, true)],
                    false,
                )
                .unwrap();
            let bound = plan.clone().with_bindings(bindings);
            assert_eq!(
                shared_formula_value(&pg, &domain.predicates, &types, &bound, &lifted, 1, false),
                formula_value(&pg, &domain.predicates, &types, &bound, &lifted, 1, false),
            );
        }
        // Rc mutation with a live weak cache key must not reuse the old value.
        let mut formula = Rc::new(Formula::Atom(Atom {
            predicate: p,
            terms: vec![Term::Object(a)],
        }));
        shared_formula_value(&pg, &domain.predicates, &types, &plan, &formula, 1, false);
        *Rc::make_mut(&mut formula) = Formula::Negation(Atom {
            predicate: p,
            terms: vec![Term::Object(a)],
        });
        assert_eq!(
            shared_formula_value(&pg, &domain.predicates, &types, &plan, &formula, 1, false),
            formula_value(&pg, &domain.predicates, &types, &plan, &formula, 1, false),
        );
    }

    #[test]
    fn tuple_formula_values_match_ground_expansion_without_transient_allocations() {
        let (domain, problem) = shared_achiever_task();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let mut pg = PlanningGraph::build_from_schemas(
            &domain.predicates,
            &ctx.init_action,
            &[],
            |ty| ctx.compatible_objects(ty),
            params.action_cost,
            false,
        );
        pg.atom_values.clear();
        pg.init_atoms.clear();
        // Include zero-cost values with different work, infinities, and costs
        // sensitive to floating-point addition order after flattening.
        let values = [
            HeuristicValue::ZERO,
            HeuristicValue::new(0.0, 9, 2.0),
            HeuristicValue::new(1.0, 3, 0.5),
            HeuristicValue::new(16_777_216.0, 1, 1.0),
        ];
        for x in 0..4 {
            for y in 0..4 {
                let atom = Atom {
                    predicate: Predicate(0),
                    terms: vec![Term::Object(Object(x)), Term::Object(Object(y))],
                };
                pg.atom_values.insert(atom.clone(), values[x as usize]);
                if y % 2 == 0 {
                    pg.init_atoms.insert(atom.clone());
                    if x % 2 == 0 {
                        pg.negation_values.insert(atom, values[y as usize]);
                    }
                }
            }
        }
        let x = Term::Variable(Variable(0));
        let y = Term::Variable(Variable(1));
        let atom = |a, b| Atom {
            predicate: Predicate(0),
            terms: vec![a, b],
        };
        let leaves = vec![
            Rc::new(Formula::True),
            Rc::new(Formula::False),
            Rc::new(Formula::Atom(atom(x, y))),
            Rc::new(Formula::Negation(atom(x, y))),
            Rc::new(Formula::Atom(atom(x, x))),
            Rc::new(Formula::Atom(atom(Term::Object(Object(3)), y))),
            Rc::new(Formula::Atom(atom(Term::Object(Object(4)), y))),
            Formula::equality(x, y),
            Formula::inequality(x, y),
        ];
        let mut formulas = leaves.clone();
        for a in &leaves {
            for b in &leaves {
                // Deliberately bypass constructors to check normalization of
                // nested conjunctions/disjunctions and embedded constants.
                formulas.push(Rc::new(Formula::Conjunction(vec![
                    a.clone(),
                    Rc::new(Formula::Conjunction(vec![b.clone(), leaves[2].clone()])),
                ])));
                formulas.push(Rc::new(Formula::Disjunction(vec![
                    a.clone(),
                    Rc::new(Formula::Disjunction(vec![b.clone(), leaves[3].clone()])),
                ])));
                formulas.push(Rc::new(Formula::Conjunction(vec![
                    a.clone(),
                    Rc::new(Formula::Disjunction(vec![b.clone(), leaves[2].clone()])),
                ])));
            }
        }
        let var_types = vec![Type(0); 3];
        let mut domains = FastMap::default();
        domains.insert(Type(0), (0..4).map(Object).collect());
        let mut scratch = atom(x, y);
        for f in &formulas {
            let prepared = TupleFormula::new(f);
            assert!(!prepared.quantified);
            for x in [None, Some(Object(0)), Some(Object(2)), Some(Object(3))] {
                for y in [Some(Object(0)), Some(Object(1)), Some(Object(4))] {
                    let subst = vec![x, y, None];
                    let ground =
                        instantiate_formula_expanded(f, &mut subst.clone(), &var_types, &domains);
                    let expected = pg.ground_formula_value(&domain.predicates, &ground).0;
                    let (actual, allocations) = crate::alloc_test::allocations_during(|| {
                        prepared.value(
                            &subst,
                            &mut scratch,
                            &pg,
                            &domain.predicates,
                            &var_types,
                            &domains,
                        )
                    });
                    assert_eq!(actual, expected, "{f:?} with {subst:?}");
                    assert_eq!(allocations, 0, "{f:?}");
                }
            }
        }

        // Quantified formulas must keep exactly the old expansion behavior,
        // including empty/unknown domains, empty binders and the budget cap.
        for size in [None, Some(0), Some(3), Some(4097)] {
            domains.clear();
            if let Some(size) = size {
                domains.insert(Type(0), (0..size).map(Object).collect());
            }
            for params in [vec![], vec![Variable(1)], vec![Variable(1), Variable(2)]] {
                for existential in [false, true] {
                    let body = Rc::new(Formula::Disjunction(vec![
                        leaves[2].clone(),
                        leaves[3].clone(),
                    ]));
                    let quantified = Rc::new(if existential {
                        Formula::Exists {
                            params: params.clone(),
                            body,
                        }
                    } else {
                        Formula::Forall {
                            params: params.clone(),
                            body,
                        }
                    });
                    let f = Rc::new(Formula::Conjunction(vec![leaves[2].clone(), quantified]));
                    let prepared = TupleFormula::new(&f);
                    assert!(prepared.quantified);
                    let subst = vec![Some(Object(0)), Some(Object(1)), None];
                    let ground =
                        instantiate_formula_expanded(&f, &mut subst.clone(), &var_types, &domains);
                    assert_eq!(
                        prepared.value(
                            &subst,
                            &mut scratch,
                            &pg,
                            &domain.predicates,
                            &var_types,
                            &domains
                        ),
                        pg.ground_formula_value(&domain.predicates, &ground).0,
                    );
                }
            }
        }
    }

    #[test]
    fn additive_graph_omits_ground_actions_without_changing_literal_values() {
        let (domain, problem) = shared_achiever_task();
        for ground_actions in [false, true] {
            for heuristic in ["ADD/ADD_COST/ADD_WORK", "ADDR/ADDR_COST/ADDR_WORK", "UCPOP"] {
                let params = Parameters {
                    ground_actions,
                    heuristic: Heuristic::parse(heuristic).unwrap(),
                    // UCPOP does not request a graph itself, but MW flaw
                    // selection does. It also needs no relaxed-plan data.
                    flaw_orders: vec![FlawSelectionOrder::parse("MW").unwrap()],
                    ..Parameters::default()
                };
                let ctx = SearchContext::new(&domain, &problem, &params);
                let initial = Plan::make_initial_plan(&ctx).unwrap();
                initial.rank_both(&ctx);
                initial.get_flaw_with(&ctx, 0);
                let pg = ctx.planning_graph();
                assert!(pg.actions.is_empty(), "{heuristic}");
                assert!(pg.pos_achievers.is_empty(), "{heuristic}");
                assert!(pg.action_pre_atoms.is_empty(), "{heuristic}");

                // The public full-graph constructor remains usable for callers
                // that need relaxed-plan extraction independently of ranking.
                let full = PlanningGraph::build_from_schemas(
                    &domain.predicates,
                    &ctx.init_action,
                    &domain.actions,
                    |ty| ctx.compatible_objects(ty),
                    params.action_cost,
                    false,
                );
                assert_eq!(full.actions.len(), 1);
                assert_eq!(pg.atom_values, full.atom_values);
                assert_eq!(pg.negation_values, full.negation_values);
                assert!(!pg.negation_values.is_empty());
                assert_eq!(full.relaxed_plan_size(&ctx, &initial, false), Some(1.0));
            }
        }
    }

    #[test]
    fn relaxed_plan_rankings_keep_shared_achievers_in_composed_heuristics() {
        let (domain, problem) = shared_achiever_task();
        for ground_actions in [false, true] {
            for (heuristic, expected) in [
                ("RELAX", vec![1.0]),
                ("RELAXR", vec![1.0]),
                ("ADD/RELAX/RELAXR", vec![2.0, 1.0, 1.0]),
                ("RELAX/ADD", vec![1.0, 2.0]),
                ("ADDR/RELAXR", vec![2.0, 1.0]),
            ] {
                let params = Parameters {
                    ground_actions,
                    heuristic: Heuristic::parse(heuristic).unwrap(),
                    search_limits: vec![100],
                    ..Parameters::default()
                };
                let ctx = SearchContext::new(&domain, &problem, &params);
                let initial = Plan::make_initial_plan(&ctx).unwrap();
                assert_eq!(initial.rank_both(&ctx).0, expected, "{heuristic}");
                assert_eq!(ctx.planning_graph().actions.len(), 1);
                let Outcome::Solved(solution) = plan(&ctx) else {
                    panic!("shared achiever should solve {heuristic}");
                };
                assert_eq!(solution.num_steps(), 1);
                crate::validate::is_valid_solution(&solution, &ctx).unwrap();
            }
        }
    }
}
