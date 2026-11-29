//! The A* search loop and the search context (problem, parameters, achiever
//! maps, and per-step variable-type registry) shared across all search nodes.

use std::cell::{Cell, RefCell};
use std::cmp::Ordering as CmpOrdering;
use std::collections::{BinaryHeap, HashMap};
use std::time::{Duration, Instant};

use crate::fasthash::FastMap;
use std::rc::{Rc, Weak};

use crate::action::ActionSchema;
use crate::bindings::{Binding, Bindings, StepVarTypes, TypeContext};
use crate::chain;
use crate::domain::Domain;
use crate::effect::Effect;
use crate::formula::{Atom, Formula, Literal, LiteralRef};
use crate::instantiate::{
    instantiate_effect, instantiate_formula, instantiate_ground_effect, instantiate_ground_formula,
    precondition_consistent,
};
use crate::params::{Parameters, SearchAlgorithm};
use crate::plan::{Plan, StepAction, GOAL_ID, INIT_ID};
use crate::problem::Metric;
use crate::problem::Problem;
use crate::rank::{Rank, RankTerm};
use crate::terms::{Object, Term, Variable};
use crate::types::{Type, OBJECT};

/// Holds the immutable context threaded through search: the problem/domain,
/// parameters, the synthetic init/goal actions, the achiever maps, and the
/// per-step variable-type registry. Replaces the C++ globals in `plans.cc`.
/// An achiever index: for each key, the actions that achieve it paired with the
/// index of the achieving effect. Keyed by predicate id for the lifted indexes
/// and by ground atom for the exact ones.
type AchieverIndex<K> = FastMap<K, Vec<(Rc<StepAction>, usize)>>;

/// Real step IDs are dense and repeatedly read for binding type checks. Keep
/// them in a direct table; synthetic and unusually large IDs retain full-width
/// keys in the sparse fallback.
#[derive(Default)]
struct StepActions {
    dense: Vec<Option<Rc<StepAction>>>,
    sparse: FastMap<usize, Rc<StepAction>>,
}

#[derive(Default)]
struct RegisteredPlan {
    steps: Weak<chain::Chain<crate::plan::Step>>,
    num_steps: usize,
    dirty: bool,
}

impl StepActions {
    fn get(&self, id: &usize) -> Option<&Rc<StepAction>> {
        if *id < 65536 {
            self.dense.get(*id).and_then(Option::as_ref)
        } else {
            self.sparse.get(id)
        }
    }

    fn insert(&mut self, id: usize, action: Rc<StepAction>) {
        if id < 65536 {
            if id >= self.dense.len() {
                self.dense.resize_with(id + 1, || None);
            }
            self.dense[id] = Some(action);
        } else {
            self.sparse.insert(id, action);
        }
    }
}

/// A reusable step and its effects within one lifted predicate bucket.
/// Stores the action, not the persistent step node: cached candidates cannot
/// retain a discarded plan's history.
pub(crate) struct ReuseCandidate {
    pub(crate) step: crate::plan::Step,
    pub(crate) effects: std::ops::Range<usize>,
}

#[derive(Default)]
struct ReuseCandidates {
    steps: Weak<chain::Chain<crate::plan::Step>>,
    buckets: FastMap<(u32, bool), Rc<[ReuseCandidate]>>,
    entries: usize,
}

/// Ground instances often repeat the same fact across many preconditions and
/// effect guards. Share those literal formulas while the actions are still
/// private to construction; occurrence IDs distinguish their later goals.
fn share_ground_literals(
    formula: &mut Rc<Formula>,
    literals: &mut FastMap<(bool, Atom), Rc<Formula>>,
) {
    match formula.as_ref() {
        Formula::Atom(atom) | Formula::Negation(atom) if atom.ground() => {
            let key = (
                matches!(formula.as_ref(), Formula::Negation(_)),
                atom.clone(),
            );
            if let Some(shared) = literals.get(&key) {
                *formula = shared.clone();
            } else {
                literals.insert(key, formula.clone());
            }
        }
        Formula::Conjunction(_) | Formula::Disjunction(_) => {
            let (Formula::Conjunction(parts) | Formula::Disjunction(parts)) = Rc::make_mut(formula)
            else {
                unreachable!()
            };
            for part in parts {
                share_ground_literals(part, literals);
            }
        }
        Formula::Exists { .. } | Formula::Forall { .. } => {
            let (Formula::Exists { body, .. } | Formula::Forall { body, .. }) =
                Rc::make_mut(formula)
            else {
                unreachable!()
            };
            share_ground_literals(body, literals);
        }
        _ => {}
    }
}

/// Share immutable ground data as each action is constructed, so the peak
/// live set never contains every duplicate literal and unconditional effect.
/// The tables are dropped before search; actions retain only their own data.
#[derive(Default)]
struct GroundActionSharing {
    literals: FastMap<(bool, Atom), Rc<Formula>>,
    effects: FastMap<(Literal, crate::effect::EffectTime), Rc<Effect>>,
}

impl GroundActionSharing {
    fn share(&mut self, action: &mut StepAction) {
        share_ground_literals(&mut action.precondition, &mut self.literals);
        for effect in &mut action.effects {
            if let Some(effect) = Rc::get_mut(effect) {
                share_ground_literals(&mut effect.condition, &mut self.literals);
                share_ground_literals(&mut effect.link_condition, &mut self.literals);
            }
            // Variables, conditional guards and strengthening constraints
            // belong to the originating action's scope. Only share effects
            // that are completely independent of that scope.
            if effect.parameters.is_empty()
                && effect.literal.atom().ground()
                && effect.condition.tautology()
                && effect.link_condition.tautology()
            {
                let key = (effect.literal.clone(), effect.when);
                if let Some(shared) = self.effects.get(&key) {
                    *effect = shared.clone();
                } else {
                    self.effects.insert(key, effect.clone());
                }
            }
        }
    }
}

pub struct SearchContext<'a> {
    pub domain: &'a Domain,
    pub problem: &'a Problem,
    pub params: &'a Parameters,
    pub init_action: Rc<StepAction>,
    pub goal_action: Rc<StepAction>,
    /// Achievers of positive literals, keyed by predicate id. Each entry is the
    /// achieving action plus the index of the achieving effect.
    achieves_pred: AchieverIndex<u32>,
    /// Achievers of negative literals, keyed by predicate id.
    achieves_neg_pred: AchieverIndex<u32>,
    /// Exact achiever index for a fully ground task: the same entries as the
    /// two predicate maps, keyed by the effect literal's atom rather than by its
    /// predicate alone. `None` when any effect literal carries a variable (every
    /// lifted run, and any forall effect), in which case the predicate maps are
    /// the only index. See [`SearchContext::literal_achievers`].
    achieves_atom: Option<AchieverIndex<Atom>>,
    /// Exact achiever index for negative literals; see `achieves_atom`.
    achieves_neg_atom: Option<AchieverIndex<Atom>>,
    /// Ranges within the lifted predicate buckets, keyed by action identity.
    /// Reuse probes need only this action's effects, not every schema and init
    /// fact with the same predicate. Entries refer to the existing buckets.
    achiever_ranges: FastMap<(usize, u32, bool), std::ops::Range<usize>>,
    /// Step-id -> action variable-type registry; populated as steps are created.
    step_var_types: RefCell<StepActions>,
    registered_plan: RefCell<RegisteredPlan>,
    reuse_candidates: RefCell<ReuseCandidates>,
    next_open_occurrence: Cell<usize>,
    /// The relaxed planning graph, built lazily on first use when the configured
    /// heuristic needs it.
    planning_graph: RefCell<Option<Rc<crate::planning_graph::PlanningGraph>>>,
    /// A small weak cache lets links to the same schema/goal formula share one
    /// literal. Weak keys prevent address reuse; neither side retains plans.
    link_literals: RefCell<Vec<(Weak<Formula>, Weak<Literal>)>>,
    /// Types of fresh variables allocated per step for universally-quantified
    /// effect instances (the renamed forall parameters in `make_link`/`separate`).
    /// Keyed by step id; each fresh variable has index `fresh_var_base + position`.
    fresh_vars: RefCell<FastMap<usize, Vec<Type>>>,
    /// Fresh indices must not depend on which sibling action currently owns a
    /// step id: siblings can have different numbers of declared variables.
    fresh_var_base: usize,
    /// The constant base of the SAS⁺ causal-link compilation (the ground original
    /// actions + their facts), built lazily on first use. Reused across every
    /// search node so the `COMPILE` heuristic only re-grounds the per-node delta
    /// (committed steps + indicators + guards). See `crate::compile`.
    compile_base: RefCell<Option<Rc<crate::compile::BaseGroundTask>>>,
    /// The translated finite-domain task, for the SAS+ LP heuristic. Built once
    /// per search: translating runs Fast Downward, which costs far more than a
    /// node. The inner `None` records that translation failed, so it is not
    /// retried at every node.
    fdr_task: RefCell<Option<Option<Rc<crate::fdr::Task>>>>,
    /// The problem-constant Sample-FF model (interned ground facts, delete-relaxed
    /// ground actions, cached initial-state fixpoint), built lazily on first use
    /// and reused across every search node. See `crate::sample_ff`.
    sample_ff_model: RefCell<Option<Rc<crate::sample_ff::SampleFfModel>>>,
    /// Every ground cost-function value the problem's `:init` assigns, keyed by
    /// the function and its arguments. Lets a ground instance be priced exactly
    /// where the schema only carries a lower bound over instances.
    pub(crate) cost_values: HashMap<(crate::functions::Function, Vec<Object>), f64>,
    /// Number of heuristic (rank) evaluations performed during search.
    pub(crate) h_evals: Cell<usize>,
    /// Total wall time spent in heuristic (rank) evaluations.
    pub(crate) h_eval_nanos: Cell<u128>,
    /// Children discarded by relaxed-reachability pruning at generation time.
    pub(crate) pruned: Cell<usize>,
    /// An external evaluator failure is not a proof of a dead end. Disable the
    /// failing backend for this search after warning once, then use h = 0.
    pub(crate) failed_compile_backends:
        RefCell<std::collections::HashSet<crate::external::FdHeuristic>>,
    /// Operator parameter domains, built on first use when `-p params` is on.
    /// See [`crate::param_domains`].
    param_domains: RefCell<Option<Rc<crate::param_domains::ParameterDomains>>>,
    joint_domains: RefCell<Option<Rc<crate::joint_domains::JointDomains>>>,
    /// The domain's operator graph and its SCCs, built on first use when
    /// `-p recursion` is on. See [`crate::opgraph`].
    operator_graph: RefCell<Option<Rc<crate::opgraph::OperatorGraph>>>,
    /// The task's lifted landmarks, extracted on first use by `-h LM`.
    landmarks: RefCell<Option<Rc<crate::landmarks::LiftedLandmarks>>>,
    /// Landmarks extracted with the FAM cuts as well, cached apart because the
    /// two extractions produce different landmark sets.
    landmarks_fam: RefCell<Option<Rc<crate::landmarks::LiftedLandmarks>>>,
    /// Lifted mutex groups, synthesised on first use when `-p cutset` is on.
    /// See [`crate::lifted_mutex`].
    lifted_mutexes: RefCell<Option<Rc<crate::lifted_mutex::LiftedMutexes>>>,
    object_symmetries: RefCell<Option<Rc<crate::symmetry::ObjectSymmetries>>>,
}

impl<'a> StepVarTypes for SearchContext<'a> {
    fn var_type(&self, var: Variable, step_id: usize) -> Type {
        let map = self.step_var_types.borrow();
        if let Some(action) = map.get(&step_id) {
            let idx = var.0 as usize;
            let base = action.var_types.len();
            if idx < base {
                return action.var_types[idx];
            }
            // A fresh forall-instance variable (index past the action's params).
            if let Some(types) = self.fresh_vars.borrow().get(&step_id) {
                if let Some(ty) = idx
                    .checked_sub(self.fresh_var_base)
                    .and_then(|i| types.get(i))
                {
                    return *ty;
                }
            }
        }
        OBJECT
    }
}

impl<'a> SearchContext<'a> {
    pub(crate) fn link_literal(&self, condition: &Rc<Formula>) -> Rc<Literal> {
        let pointer = Rc::as_ptr(condition);
        let slot = ((pointer as usize >> 4) as u64).wrapping_mul(0x517cc1b727220a95) >> 56;
        let mut cache = self.link_literals.borrow_mut();
        if cache.is_empty() {
            cache.resize_with(256, || (Weak::new(), Weak::new()));
        }
        let entry = &mut cache[slot as usize];
        if entry.0.as_ptr() == pointer {
            if let Some(literal) = entry.1.upgrade() {
                return literal;
            }
        }
        let literal = Rc::new(match condition.as_ref() {
            Formula::Atom(atom) => Literal::Atom(atom.clone()),
            Formula::Negation(atom) => Literal::Negation(atom.clone()),
            _ => panic!("a causal link requires a literal condition"),
        });
        *entry = (Rc::downgrade(condition), Rc::downgrade(&literal));
        literal
    }

    pub fn new(domain: &'a Domain, problem: &'a Problem, params: &'a Parameters) -> Self {
        // Goal action.
        let goal_action = Rc::new(StepAction {
            name: String::new(),
            parameters: Vec::new(),
            arguments: Vec::new(),
            precondition: problem.goal.clone(),
            effects: Vec::new(),
            cost: 0,
            var_types: problem.goal_var_types.clone(),
        });
        // Init action: effects = init atoms (positive), in declaration order.
        let init_effects: Vec<Rc<Effect>> = problem
            .init_order
            .iter()
            .map(|a| Rc::new(Effect::new(Literal::Atom(a.clone()))))
            .collect();
        let init_action = Rc::new(StepAction {
            name: "<init 0>".to_string(),
            parameters: Vec::new(),
            arguments: Vec::new(),
            precondition: Rc::new(Formula::True),
            effects: init_effects,
            cost: 0,
            var_types: Vec::new(),
        });

        let mut ctx = SearchContext {
            domain,
            problem,
            params,
            init_action: init_action.clone(),
            goal_action: goal_action.clone(),
            achieves_pred: FastMap::default(),
            achieves_neg_pred: FastMap::default(),
            achieves_atom: None,
            achieves_neg_atom: None,
            achiever_ranges: FastMap::default(),
            step_var_types: RefCell::new(StepActions::default()),
            registered_plan: RefCell::new(RegisteredPlan::default()),
            reuse_candidates: RefCell::new(ReuseCandidates::default()),
            next_open_occurrence: Cell::new(1),
            planning_graph: RefCell::new(None),
            link_literals: RefCell::new(Vec::new()),
            fresh_vars: RefCell::new(FastMap::default()),
            fresh_var_base: domain
                .actions
                .iter()
                .map(|a| a.var_types.len())
                .chain(std::iter::once(problem.goal_var_types.len()))
                .max()
                .unwrap_or(0),
            compile_base: RefCell::new(None),
            fdr_task: RefCell::new(None),
            sample_ff_model: RefCell::new(None),
            cost_values: crate::parser::lower::cost_function_values(problem),
            h_evals: Cell::new(0),
            h_eval_nanos: Cell::new(0),
            pruned: Cell::new(0),
            failed_compile_backends: RefCell::new(std::collections::HashSet::new()),
            param_domains: RefCell::new(None),
            joint_domains: RefCell::new(None),
            operator_graph: RefCell::new(None),
            lifted_mutexes: RefCell::new(None),
            object_symmetries: RefCell::new(None),
            landmarks: RefCell::new(None),
            landmarks_fam: RefCell::new(None),
        };
        ctx.step_var_types
            .borrow_mut()
            .insert(GOAL_ID, goal_action.clone());
        ctx.step_var_types
            .borrow_mut()
            .insert(INIT_ID, init_action.clone());
        ctx.build_achievers();
        ctx
    }

    /// Builds the predicate -> achievers maps. In ground mode, uses FD's
    /// reachability-based grounder when available, falling back to naive
    /// Cartesian instantiation otherwise.
    fn build_achievers(&mut self) {
        let mut actions: Vec<Rc<StepAction>> = if self.params.ground_actions {
            self.fd_reachable_ground_actions()
        } else {
            self.domain
                .actions
                .iter()
                .map(|a| Rc::new(schema_to_action(a)))
                .collect()
        };
        // With `-p params`, drop action instances whose arguments lie outside
        // their parameter domains before they ever become achievers. In ground
        // mode this removes them from every open condition's candidate set at
        // once, for a single up-front cost; in lifted mode it removes whole
        // schemas that have no viable instance at all.
        if self.params.prune.params {
            let domains = self.param_domains();
            actions.retain(|action| {
                if action.arguments.is_empty() {
                    domains.schema_viable(&action.name)
                } else {
                    domains.permits_arguments(&action.name, &action.arguments)
                }
            });
        }
        for action in &actions {
            for (idx, effect) in action.effects.iter().enumerate() {
                let pred = effect.literal.atom().predicate.0;
                let map = if effect.literal.negative() {
                    &mut self.achieves_neg_pred
                } else {
                    &mut self.achieves_pred
                };
                map.entry(pred).or_default().push((action.clone(), idx));
            }
        }
        // Init action achieves positive literals.
        for (idx, effect) in self.init_action.effects.iter().enumerate() {
            let pred = effect.literal.atom().predicate.0;
            self.achieves_pred
                .entry(pred)
                .or_default()
                .push((self.init_action.clone(), idx));
        }
        self.build_atom_achievers();
        if self.achieves_atom.is_none() {
            for (negative, map) in [
                (false, &self.achieves_pred),
                (true, &self.achieves_neg_pred),
            ] {
                for (&predicate, entries) in map {
                    for (i, (action, _)) in entries.iter().enumerate() {
                        self.achiever_ranges
                            .entry((Rc::as_ptr(action) as usize, predicate, negative))
                            .and_modify(|range| range.end = i + 1)
                            .or_insert(i..i + 1);
                    }
                }
            }
        }
    }

    /// Builds the exact, atom-keyed achiever index from the predicate-keyed
    /// ones. A ground open condition otherwise scans every effect sharing its
    /// predicate and unifies each: on gripper-20 that is every `drop` in the
    /// task for one `(at ball_i room_j)`, of which two can match.
    ///
    /// Only a wholly ground task can be indexed this way -- one variable in one
    /// effect literal (a forall parameter, or any lifted run) makes the atom an
    /// unsound key, because that effect can achieve atoms it is not equal to.
    /// Giving up on the whole index then, rather than per predicate, keeps the
    /// lookup a single branch on the hot path.
    fn build_atom_achievers(&mut self) {
        let ground = |m: &FastMap<u32, Vec<(Rc<StepAction>, usize)>>| {
            m.values().flatten().all(|(action, idx)| {
                let effect = &action.effects[*idx];
                effect.parameters.is_empty() && effect.literal.atom().ground()
            })
        };
        if !ground(&self.achieves_pred) || !ground(&self.achieves_neg_pred) {
            return;
        }
        // Preserve each predicate bucket's order within its atom buckets: the
        // achiever order decides the order refinements are generated in, and
        // that decides which optimal plan A* returns.
        let index = |m: &FastMap<u32, Vec<(Rc<StepAction>, usize)>>| {
            let mut out: FastMap<Atom, Vec<(Rc<StepAction>, usize)>> = FastMap::default();
            for entry in m.values().flatten() {
                let atom = entry.1;
                let key = entry.0.effects[atom].literal.atom().clone();
                out.entry(key).or_default().push(entry.clone());
            }
            out
        };
        self.achieves_atom = Some(index(&self.achieves_pred));
        self.achieves_neg_atom = Some(index(&self.achieves_neg_pred));
    }

    /// Naively instantiates every schema over all type-compatible argument
    /// tuples (no planning graph). Used in ground mode and by the SAS⁺
    /// compilation grounder (`crate::compile::ground_task`).
    pub(crate) fn ground_actions(&self) -> Vec<Rc<StepAction>> {
        let mut out = Vec::new();
        let mut sharing = GroundActionSharing::default();
        for schema in &self.domain.actions {
            let domains: Vec<Vec<Object>> = schema
                .parameters
                .iter()
                .map(|&p| {
                    let ty = schema.var_types[p.0 as usize];
                    self.compatible_objects(ty)
                })
                .collect();
            let mut tuple: Vec<Object> = Vec::with_capacity(schema.parameters.len());
            self.instantiate(schema, &domains, 0, &mut tuple, &mut out, &mut sharing);
        }
        out.retain(|a| self.statically_applicable(&a.precondition));
        out
    }

    /// Whether every static literal in the top-level conjunction of a ground
    /// precondition holds initially. No action changes a static predicate, so
    /// an instance failing one (`board(a, c1)` with `(auto a)` false) can never
    /// apply; Cartesian grounding would otherwise keep it.
    fn statically_applicable(&self, precondition: &Formula) -> bool {
        let fixed = |a: &Atom| a.ground() && self.domain.predicates.is_static(a.predicate);
        match precondition {
            Formula::Conjunction(cs) => cs.iter().all(|c| self.statically_applicable(c)),
            Formula::Atom(a) if fixed(a) => self.problem.init_atoms.contains(a),
            Formula::Negation(a) if fixed(a) => !self.problem.init_atoms.contains(a),
            _ => true,
        }
    }

    fn instantiate(
        &self,
        schema: &ActionSchema,
        domains: &[Vec<Object>],
        depth: usize,
        tuple: &mut Vec<Object>,
        out: &mut Vec<Rc<StepAction>>,
        sharing: &mut GroundActionSharing,
    ) {
        if depth == schema.parameters.len() {
            if let Some(mut a) = self.instantiate_tuple(schema, tuple) {
                if self.params.ground_actions {
                    sharing.share(Rc::get_mut(&mut a).unwrap());
                }
                out.push(a);
            }
            return;
        }
        for &obj in &domains[depth] {
            tuple.push(obj);
            self.instantiate(schema, domains, depth + 1, tuple, out, sharing);
            tuple.pop();
        }
    }

    /// Instantiates a schema with a concrete object tuple, returning the ground
    /// action, or `None` if its static (in)equality preconditions are violated.
    pub(crate) fn instantiate_tuple(
        &self,
        schema: &ActionSchema,
        tuple: &[Object],
    ) -> Option<Rc<StepAction>> {
        let mut subst: Vec<Option<Object>> = vec![None; schema.var_types.len()];
        for (i, &p) in schema.parameters.iter().enumerate() {
            subst[p.0 as usize] = Some(tuple[i]);
        }
        if !precondition_consistent(&schema.precondition, &subst) {
            return None;
        }
        let precondition = if self.params.ground_actions {
            instantiate_ground_formula(&schema.precondition, &subst)
        } else {
            instantiate_formula(&schema.precondition, &subst)
        };
        let effects: Vec<Rc<Effect>> = schema
            .effects
            .iter()
            .map(|e| {
                Rc::new(if self.params.ground_actions {
                    instantiate_ground_effect(e, &subst)
                } else {
                    instantiate_effect(e, &subst)
                })
            })
            .collect();
        Some(Rc::new(StepAction {
            name: schema.name.clone(),
            parameters: Vec::new(),
            arguments: tuple.to_vec(),
            precondition,
            effects,
            // A ground instance knows its own cost arguments, so a
            // parameterised cost resolves exactly here rather than staying at
            // the schema's minimum-over-instances bound.
            cost: schema
                .instance_cost(tuple, &self.cost_values)
                .unwrap_or(schema.cost),
            // Schema parameters are substituted, but quantified variables in
            // preconditions and effects still use their original indices.
            var_types: schema.var_types.clone(),
        }))
    }

    /// The set of **reachable** ground actions, grounded by Fast Downward's
    /// (heavily optimised) translator rather than naive Cartesian instantiation.
    /// We translate the original problem once, read the reachable ground operator
    /// names from the SAS⁺ output, and re-instantiate them from our schemas. Used
    /// to build the compact base of the `COMPILE` heuristic's SAS⁺ task; falls
    /// back to `ground_actions` if FD is unavailable or the output is unusable.
    pub(crate) fn fd_reachable_ground_actions(&self) -> Vec<Rc<StepAction>> {
        match self.try_fd_reachable_ground_actions() {
            Some(actions) if !actions.is_empty() => actions,
            _ => self.ground_actions(),
        }
    }

    fn try_fd_reachable_ground_actions(&self) -> Option<Vec<Rc<StepAction>>> {
        let (domain_pddl, problem_pddl) =
            crate::pddl_emit::emit_original(self.domain, self.problem);
        let sas = crate::external::run_fd_translate(&domain_pddl, &problem_pddl).ok()?;

        // Build case-insensitive name lookups for schemas and objects.
        let schema_by_name: HashMap<String, &ActionSchema> = self
            .domain
            .actions
            .iter()
            .map(|a| (a.name.to_ascii_lowercase(), a))
            .collect();
        let mut object_by_name: HashMap<String, Object> = HashMap::new();
        for (o, _) in self.domain.constants.owned_objects() {
            let n = self
                .domain
                .constants
                .object_name(None, o)
                .to_ascii_lowercase();
            object_by_name.insert(n, o);
        }
        for (o, _) in self.problem.objects.owned_objects() {
            let n = self
                .problem
                .objects
                .object_name(Some(&self.domain.constants), o)
                .to_ascii_lowercase();
            object_by_name.insert(n, o);
        }

        // Parse operator names (the line following each `begin_operator`).
        let mut out = Vec::new();
        let mut sharing = GroundActionSharing::default();
        let mut lines = sas.lines();
        while let Some(line) = lines.next() {
            if line.trim() != "begin_operator" {
                continue;
            }
            let Some(name) = lines.next() else { break };
            let mut toks = name.split_whitespace();
            let Some(action) = toks.next() else { continue };
            let Some(schema) = schema_by_name.get(action) else {
                continue;
            };
            let args: Option<Vec<Object>> = toks.map(|t| object_by_name.get(t).copied()).collect();
            let Some(args) = args else { continue };
            if args.len() != schema.parameters.len() {
                continue;
            }
            if let Some(mut a) = self.instantiate_tuple(schema, &args) {
                if self.params.ground_actions {
                    sharing.share(Rc::get_mut(&mut a).unwrap());
                }
                out.push(a);
            }
        }
        Some(out)
    }

    /// Objects compatible with a type (objects + domain constants).
    pub fn compatible_objects(&self, ty: Type) -> Vec<Object> {
        let mut result = Vec::new();
        for (o, oty) in self.domain.constants.owned_objects() {
            if self.domain.types.subtype(oty, ty) {
                result.push(o);
            }
        }
        for (o, oty) in self.problem.objects.owned_objects() {
            if self.domain.types.subtype(oty, ty) {
                result.push(o);
            }
        }
        result
    }

    pub fn planning_graph(&self) -> Rc<crate::planning_graph::PlanningGraph> {
        if self.planning_graph.borrow().is_none() {
            let pg = crate::planning_graph::PlanningGraph::build_from_schemas_with_relaxed_plan(
                &self.domain.predicates,
                &self.init_action,
                &self.domain.actions,
                |ty| self.compatible_objects(ty),
                self.params.action_cost,
                self.problem.metric == Some(Metric::MinimizeTotalCost),
                self.params.heuristic.needs_relaxed_plan(),
            );
            *self.planning_graph.borrow_mut() = Some(Rc::new(pg));
        }
        self.planning_graph.borrow().clone().unwrap()
    }

    /// Operator parameter domains, computed once per search.
    pub fn param_domains(&self) -> Rc<crate::param_domains::ParameterDomains> {
        if self.param_domains.borrow().is_none() {
            let domains =
                crate::param_domains::ParameterDomains::compute(self.domain, self.problem);
            *self.param_domains.borrow_mut() = Some(Rc::new(domains));
        }
        self.param_domains.borrow().clone().unwrap()
    }

    pub(crate) fn joint_domains(&self) -> Rc<crate::joint_domains::JointDomains> {
        if self.joint_domains.borrow().is_none() {
            let domains = self.planning_graph().joint_parameter_domains(
                &self.domain.actions,
                &self.domain.predicates,
                |ty| self.compatible_objects(ty),
            );
            *self.joint_domains.borrow_mut() = Some(Rc::new(domains));
        }
        self.joint_domains.borrow().clone().unwrap()
    }

    /// The task's lifted landmarks, extracted once per search. `fam` also cuts
    /// the mutex groups' transition graphs, which needs those groups and so
    /// costs a synthesis on top of the backchaining.
    pub fn landmarks(&self, fam: bool) -> Rc<crate::landmarks::LiftedLandmarks> {
        let cache = if fam {
            &self.landmarks_fam
        } else {
            &self.landmarks
        };
        if cache.borrow().is_none() {
            let extracted = if fam {
                let mutexes = self.lifted_mutexes();
                crate::landmarks::LiftedLandmarks::extract_with_mutexes(
                    self.domain,
                    self.problem,
                    &mutexes,
                )
            } else {
                crate::landmarks::LiftedLandmarks::extract(self.domain, self.problem)
            };
            *cache.borrow_mut() = Some(Rc::new(extracted));
        }
        cache.borrow().clone().unwrap()
    }

    /// The domain's lifted mutex groups, synthesised once per search.
    pub fn lifted_mutexes(&self) -> Rc<crate::lifted_mutex::LiftedMutexes> {
        if self.lifted_mutexes.borrow().is_none() {
            let mutexes = crate::lifted_mutex::LiftedMutexes::synthesise(self.domain, self.problem);
            *self.lifted_mutexes.borrow_mut() = Some(Rc::new(mutexes));
        }
        self.lifted_mutexes.borrow().clone().unwrap()
    }

    /// The task's interchangeable objects, computed once per search.
    pub fn object_symmetries(&self) -> Rc<crate::symmetry::ObjectSymmetries> {
        if self.object_symmetries.borrow().is_none() {
            let symmetries = crate::symmetry::ObjectSymmetries::compute(self.domain, self.problem);
            *self.object_symmetries.borrow_mut() = Some(Rc::new(symmetries));
        }
        self.object_symmetries.borrow().clone().unwrap()
    }

    /// The domain's operator graph, computed once per search.
    pub fn operator_graph(&self) -> Rc<crate::opgraph::OperatorGraph> {
        if self.operator_graph.borrow().is_none() {
            let graph = crate::opgraph::OperatorGraph::build(self.domain);
            *self.operator_graph.borrow_mut() = Some(Rc::new(graph));
        }
        self.operator_graph.borrow().clone().unwrap()
    }

    /// Effective cost of inserting an action under the selected cost model.
    pub fn action_cost(&self, action: &StepAction) -> usize {
        let declared = if self.problem.metric == Some(Metric::MinimizeTotalCost) {
            action.cost
        } else {
            1
        };
        self.params.action_cost.resolve(declared)
    }

    /// Returns the constant base of the SAS⁺ causal-link compilation (ground
    /// original actions + their facts), building it on first use. Shared across
    /// all search nodes by the `COMPILE` heuristic's fast path.
    pub fn compile_base(&self) -> Rc<crate::compile::BaseGroundTask> {
        if self.compile_base.borrow().is_none() {
            let base = crate::compile::build_base(self);
            *self.compile_base.borrow_mut() = Some(Rc::new(base));
        }
        self.compile_base.borrow().clone().unwrap()
    }

    /// The translated finite-domain task, or `None` if translation failed.
    /// Translation runs Fast Downward, so it happens once per search.
    pub fn fdr_task(&self) -> Option<Rc<crate::fdr::Task>> {
        if self.fdr_task.borrow().is_none() {
            let translated = crate::fdr_pocl::translate(self).ok().map(Rc::new);
            *self.fdr_task.borrow_mut() = Some(translated);
        }
        self.fdr_task.borrow().clone().flatten()
    }

    /// Returns the problem-constant Sample-FF model (interned facts, delete-relaxed
    /// ground actions, cached initial fixpoint), building it on first use. Shared
    /// across all search nodes by the `SAMPLE_FF` heuristic.
    pub fn sample_ff_model(&self) -> Rc<crate::sample_ff::SampleFfModel> {
        if self.sample_ff_model.borrow().is_none() {
            let model = crate::sample_ff::SampleFfModel::build(self);
            *self.sample_ff_model.borrow_mut() = Some(Rc::new(model));
        }
        self.sample_ff_model.borrow().clone().unwrap()
    }

    pub fn literal_achievers(&self, literal: &Literal) -> Option<&[(Rc<StepAction>, usize)]> {
        self.literal_achievers_ref(literal.into())
    }

    pub(crate) fn literal_achievers_ref(
        &self,
        literal: LiteralRef<'_>,
    ) -> Option<&[(Rc<StepAction>, usize)]> {
        let atom = literal.atom();
        // A ground condition against a ground task: answer exactly. The
        // achievers dropped here are precisely those `new_link` would have
        // unified against and rejected, so the refinements produced -- and
        // their order -- are unchanged.
        let exact = if literal.negative() {
            &self.achieves_neg_atom
        } else {
            &self.achieves_atom
        };
        if let Some(map) = exact {
            if atom.ground() {
                return map.get(atom).map(|v| v.as_slice());
            }
        }
        let pred = atom.predicate.0;
        let map = if literal.negative() {
            &self.achieves_neg_pred
        } else {
            &self.achieves_pred
        };
        map.get(&pred).map(|v| v.as_slice())
    }

    /// Builds a [`TypeContext`] over the current tables.
    pub fn type_ctx(&self) -> TypeContext<'_> {
        TypeContext {
            types: &self.domain.types,
            objects: &self.problem.objects,
            constants: &self.domain.constants,
            step_vars: self,
        }
    }

    /// Reads the clock, but only when `h_eval_ms` will be reported. See
    /// [`Parameters::time_h_evals`].
    #[inline]
    pub(crate) fn h_eval_start(&self) -> Option<Instant> {
        self.params.time_h_evals.then(Instant::now)
    }

    /// Accumulates one heuristic (rank) evaluation into the search stats,
    /// adding its duration when [`Self::h_eval_start`] took a reading.
    #[inline]
    pub(crate) fn record_h_eval(&self, started: Option<Instant>) {
        self.h_evals.set(self.h_evals.get() + 1);
        if let Some(started) = started {
            self.h_eval_nanos
                .set(self.h_eval_nanos.get() + started.elapsed().as_nanos());
        }
    }

    /// Registers a step's action for variable-type lookups.
    /// The action currently registered for a step id, if any. Step ids repeat
    /// across sibling plans, so this answers for the plan most recently
    /// registered — which is the one being refined.
    pub fn step_action(&self, step_id: usize) -> Option<Rc<StepAction>> {
        self.step_var_types.borrow().get(&step_id).cloned()
    }

    /// Reuse probes share one literal bucket and usually revisit a handful of
    /// schemas across many committed steps. Resolve the bucket once and keep
    /// four action ranges inline for this pass only. Larger schema sets fall
    /// back to the range index without allocating or retaining plan state.
    /// Ground tasks still use their exact atom bucket, in its original order.
    pub(crate) fn reuse_achievers<'s>(
        &'s self,
        literal: LiteralRef<'_>,
    ) -> impl FnMut(&Rc<StepAction>) -> &'s [(Rc<StepAction>, usize)] + 's {
        let all = self.literal_achievers_ref(literal).unwrap_or(&[]);
        let predicate = literal.atom().predicate.0;
        let negative = literal.negative();
        let mut cached = [(std::ptr::null::<StepAction>(), &[][..]); 4];
        let mut used = 0;
        move |action| {
            if self.achieves_atom.is_some() {
                return all;
            }
            let pointer = Rc::as_ptr(action);
            if let Some((_, entries)) = cached[..used].iter().find(|(p, _)| *p == pointer) {
                return *entries;
            }
            let entries = self
                .achiever_ranges
                .get(&(pointer as usize, predicate, negative))
                .map_or(&[][..], |range| &all[range.clone()]);
            if used < cached.len() {
                cached[used] = (pointer, entries);
                used += 1;
            }
            entries
        }
    }

    /// Reuse counts for different flaws often traverse the same steps. Cache
    /// just the steps with effects of this sign/predicate, in their original
    /// order. Bindings and orderings are deliberately checked by each caller.
    /// Exact ground buckets retain the existing atom-specific path.
    pub(crate) fn reuse_candidates(
        &self,
        plan: &Plan,
        literal: LiteralRef<'_>,
    ) -> Option<Rc<[ReuseCandidate]>> {
        if self.achieves_atom.is_some() || plan.num_steps < 8 || plan.num_steps > 2048 {
            return None;
        }
        let root = plan.steps.as_ref()?;
        let key = (literal.atom().predicate.0, literal.negative());
        let mut cache = self.reuse_candidates.borrow_mut();
        if cache.steps.as_ptr() != Rc::as_ptr(root) {
            cache.buckets.clear();
            cache.entries = 0;
            cache.steps = Rc::downgrade(root);
        }
        if let Some(candidates) = cache.buckets.get(&key) {
            return Some(candidates.clone());
        }
        if cache.buckets.len() >= 16 || cache.entries + plan.num_steps + 2 > 4096 {
            return None;
        }
        let candidates: Rc<[ReuseCandidate]> = chain::iter(&plan.steps)
            .filter_map(|step| {
                self.achiever_ranges
                    .get(&(Rc::as_ptr(&step.action) as usize, key.0, key.1))
                    .map(|effects| ReuseCandidate {
                        step: step.clone(),
                        effects: effects.clone(),
                    })
            })
            .collect();
        cache.entries += candidates.len();
        cache.buckets.insert(key, candidates.clone());
        Some(candidates)
    }

    pub fn register_step(&self, step_id: usize, action: &Rc<StepAction>) {
        let mut registered = self.registered_plan.borrow_mut();
        if step_id <= registered.num_steps || step_id == GOAL_ID {
            registered.dirty = true;
        }
        self.step_var_types
            .borrow_mut()
            .insert(step_id, action.clone());
    }

    pub(crate) fn open_occurrence(&self) -> usize {
        let id = self.next_open_occurrence.get();
        self.next_open_occurrence.set(
            id.checked_add(1)
                .expect("open-condition identity exhausted"),
        );
        id
    }

    pub(crate) fn register_plan(&self, plan: &Plan) {
        let mut registered = self.registered_plan.borrow_mut();
        if !registered.dirty
            && plan
                .steps
                .as_ref()
                .is_some_and(|steps| registered.steps.as_ptr() == Rc::as_ptr(steps))
        {
            return;
        }
        let mut actions = self.step_var_types.borrow_mut();
        for step in chain::iter(&plan.steps) {
            actions.insert(step.id, step.action.clone());
        }
        registered.steps = plan.steps.as_ref().map_or_else(Weak::new, Rc::downgrade);
        registered.num_steps = plan.num_steps;
        registered.dirty = false;
    }

    /// Re-points the step-action map at `plan`'s own newest step.
    ///
    /// `step_var_types` is keyed by step id alone, but ids repeat across a
    /// parent's sibling refinements, so without this the last sibling
    /// registered would decide the parameter types used to rank all of them.
    /// A refinement adds at most one step, consed onto the chain's head.
    pub fn register_newest_step(&self, plan: &Plan, parent_num_steps: usize) {
        if plan.num_steps > parent_num_steps {
            if let Some(chain) = &plan.steps {
                self.register_step(chain.head.id, &chain.head.action);
            }
        }
    }

    /// Allocates a fresh variable scoped to `step_id` with type `ty`, used for a
    /// universally-quantified effect instance (the renamed forall parameter).
    /// Its index lies past the step's action parameters; [`var_type`] resolves it
    /// via `fresh_vars`.
    pub fn fresh_forall_var(&self, step_id: usize, ty: Type) -> Variable {
        let mut fresh = self.fresh_vars.borrow_mut();
        let v = fresh.entry(step_id).or_default();
        let idx = self.fresh_var_base + v.len();
        v.push(ty);
        Variable(idx as u32)
    }

    /// Universal-base expansion of a forall body: conjoins the body over the
    /// cartesian product of all type-compatible objects for each parameter.
    pub fn universal_base(
        &self,
        params: &[Variable],
        body: &Rc<Formula>,
        step_id: usize,
    ) -> Rc<Formula> {
        let tctx = self.type_ctx();
        let obj_lists: Vec<Vec<Object>> = params
            .iter()
            .map(|&p| tctx.compatible_objects(self.var_type(p, step_id)))
            .collect();
        // Cartesian product of object choices for the parameters.
        let mut combos: Vec<HashMap<Variable, Term>> = vec![HashMap::new()];
        for (i, &p) in params.iter().enumerate() {
            let mut next = Vec::new();
            for combo in &combos {
                for &o in &obj_lists[i] {
                    let mut c = combo.clone();
                    c.insert(p, Term::Object(o));
                    next.push(c);
                }
            }
            combos = next;
        }
        Formula::conjoin_all(combos.iter().map(|combo| body.substitute(combo)))
    }
}

/// Converts a schema into a `StepAction` (lifted). Registers nothing; the schema
/// id maps the step to its var_types via the registry.
fn schema_to_action(schema: &ActionSchema) -> StepAction {
    StepAction {
        name: schema.name.clone(),
        parameters: schema.parameters.clone(),
        arguments: Vec::new(),
        precondition: schema.precondition.clone(),
        effects: schema.effects.clone(),
        cost: schema.cost,
        var_types: schema.var_types.clone(),
    }
}

/// A plan wrapped for the priority queue. Lower rank is better; ties broken by
/// subsequent rank elements. Ordered so the best plan is greatest (Rust's
/// `BinaryHeap` is a max-heap; the best plan must sort largest to be popped).
struct QueuedPlan {
    plan: Rc<Plan>,
    rank: Rank,
    /// When true the rank is a cheap proxy (parent's h + structural tiebreakers)
    /// and the real h must be computed when this plan is popped. Used by
    /// `LazyGbfs` and `LazyGbfsDual`.
    is_lazy: bool,
}

impl PartialEq for QueuedPlan {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == CmpOrdering::Equal
    }
}
impl Eq for QueuedPlan {}
impl PartialOrd for QueuedPlan {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}
impl Ord for QueuedPlan {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        // Greater = better, so the heap pops the best plan. Smaller rank is better.
        self.rank
            .better_first(&other.rank, || self.plan.id.get(), || other.plan.id.get())
    }
}

/// The usual eager ADD rank contains one score and an optional FIFO/LIFO
/// tiebreaker. Store its ID tag in padding beside the score; the exact ID stays
/// in the plan. This replaces the six-term general rank in every queue slot.
/// Equal scores use the same heap ordering as the general comparator.
struct ScoreQueuedPlan {
    plan: Rc<Plan>,
    score: f32,
    /// 0: no tie term, 1: FIFO, 2: LIFO. Fits in the score's alignment padding.
    tie: u8,
}

impl ScoreQueuedPlan {
    fn rank(&self) -> Rank {
        let mut rank = Rank::from_slice(&[self.score]);
        match self.tie {
            1 => rank.push_fifo(self.plan.id.get()),
            2 => rank.push_lifo(self.plan.id.get()),
            _ => {}
        }
        rank
    }
}

impl PartialEq for ScoreQueuedPlan {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == CmpOrdering::Equal
    }
}
impl Eq for ScoreQueuedPlan {}
impl PartialOrd for ScoreQueuedPlan {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}
impl Ord for ScoreQueuedPlan {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        if self.tie != other.tie {
            return self.rank().better_first(
                &other.rank(),
                || self.plan.id.get(),
                || other.plan.id.get(),
            );
        }
        self.score
            .partial_cmp(&other.score)
            .unwrap_or_else(|| self.score.is_nan().cmp(&other.score.is_nan()))
            .reverse()
            .then_with(|| match self.tie {
                1 => other.plan.id.get().cmp(&self.plan.id.get()),
                2 => self.plan.id.get().cmp(&other.plan.id.get()),
                _ => CmpOrdering::Equal,
            })
    }
}

enum PlanQueue {
    Scores(BinaryHeap<ScoreQueuedPlan>),
    General(BinaryHeap<QueuedPlan>),
}

impl PlanQueue {
    fn new(single_score: bool) -> Self {
        if single_score {
            Self::Scores(BinaryHeap::new())
        } else {
            Self::General(BinaryHeap::new())
        }
    }
    fn push(&mut self, entry: QueuedPlan) {
        match self {
            Self::Scores(heap) => {
                assert!(!entry.is_lazy, "lazy proxies require a general queue");
                let (score, tie) = entry
                    .rank
                    .score_queue_key()
                    .expect("queue configured for one score and optional ID");
                heap.push(ScoreQueuedPlan {
                    plan: entry.plan,
                    score,
                    tie,
                });
            }
            Self::General(heap) => heap.push(entry),
        }
    }
    fn pop(&mut self) -> Option<QueuedPlan> {
        match self {
            Self::Scores(heap) => heap.pop().map(|entry| {
                let rank = entry.rank();
                QueuedPlan {
                    plan: entry.plan,
                    rank,
                    is_lazy: false,
                }
            }),
            Self::General(heap) => heap.pop(),
        }
    }
    fn len(&self) -> usize {
        match self {
            Self::Scores(heap) => heap.len(),
            Self::General(heap) => heap.len(),
        }
    }
    fn clear(&mut self) {
        match self {
            Self::Scores(heap) => heap.clear(),
            Self::General(heap) => heap.clear(),
        }
    }
    fn prune(&mut self, keep: usize) -> usize {
        match self {
            Self::Scores(heap) => crate::memory::prune_heap(heap, keep),
            Self::General(heap) => crate::memory::prune_heap(heap, keep),
        }
    }
    fn trim_all(queues: &mut [Self], keep: usize) -> usize {
        let total: usize = queues.iter().map(Self::len).sum();
        if total <= keep {
            return 0;
        }
        queues
            .iter_mut()
            .filter(|queue| queue.len() != 0)
            .map(|queue| {
                let share = ((queue.len() as u128 * keep as u128) / total as u128) as usize;
                queue.prune(share.max(1))
            })
            .sum()
    }
}

pub enum Outcome {
    /// A complete (and, for lifted mode, fully instantiated) plan was found.
    Solved(Rc<Plan>),
    /// The search-node limit was reached before a solution was found.
    LimitReached,
    /// The search space was exhausted without finding a solution.
    NoSolution,
}

/// Search-space statistics for one `plan` invocation. Exposed so benchmarking
/// harnesses can record per-run node counts without scraping stderr.
#[derive(Clone, Copy, Debug, Default)]
pub struct SearchStats {
    /// Plans pushed onto a search queue (search nodes generated).
    pub nodes_generated: usize,
    /// Plans dequeued and refined (search nodes visited/expanded).
    pub nodes_visited: usize,
    /// Heuristic (rank) evaluations performed.
    pub h_evals: usize,
    /// Total milliseconds spent in heuristic (rank) evaluations.
    pub h_eval_ms: u128,
    /// Children discarded by relaxed-reachability pruning at generation time.
    pub pruned: usize,
    /// Largest number of real steps seen in an expanded partial plan.
    pub max_steps: usize,
    /// Largest number of open conditions seen in an expanded partial plan.
    pub max_open_conditions: usize,
    /// Largest number of threats seen in an expanded partial plan.
    pub max_threats: usize,
    /// Largest primary open-list size observed during search.
    pub max_queued: usize,
    /// Queued plans discarded by an open-list bound (`--max-queued`,
    /// `--mem-mb`). Zero unless one is set; see [`crate::memory`].
    pub dropped: usize,
    /// Why the search stopped short, when a budget rather than the search
    /// itself ended it. The outcome is [`Outcome::LimitReached`] here as it is
    /// for the node limit; this is what tells them apart, and which budget it
    /// was. See [`crate::memory::SearchStop`].
    pub stopped: Option<crate::memory::StopReason>,
}

/// A point-in-time view of an active search, delivered after an expansion.
///
/// The callback APIs expose this representation-neutral snapshot so command-line
/// clients can render useful progress without coupling either search engine to
/// stderr, a terminal UI, or a particular logging framework.
#[derive(Clone, Copy, Debug)]
pub struct SearchProgress {
    /// Time spent in the search loop (task construction/translation excluded).
    pub elapsed: Duration,
    pub nodes_generated: usize,
    pub nodes_visited: usize,
    /// Number of nodes waiting in the primary open lists. Secondary queue
    /// duplicates used by dual-queue algorithms are deliberately excluded.
    pub queued: usize,
    pub h_evals: usize,
    pub h_eval_ms: u128,
    pub pruned: usize,
    /// Queued plans discarded by an open-list bound so far.
    pub dropped: usize,
    /// The process's resident set in kilobytes, sampled at most every 100 ms;
    /// zero where it cannot be measured.
    pub resident_kb: u64,
    /// Shape of the partial plan expanded for this update.
    pub current_steps: usize,
    pub current_open_conditions: usize,
    pub current_threats: usize,
    /// Zero-based index of the active flaw-selection order.
    pub flaw_order: usize,
}

pub fn plan(ctx: &SearchContext) -> Outcome {
    plan_with_stats(ctx).0
}

/// Like [`plan_with_stats`], while also reporting a snapshot after each node
/// expansion. The callback decides how often to render or persist snapshots;
/// the search engine itself remains silent.
pub fn plan_with_progress(
    ctx: &SearchContext,
    progress: &mut dyn FnMut(SearchProgress),
) -> (Outcome, SearchStats) {
    plan_impl(ctx, Some(progress))
}

/// Pops the next plan to expand from the primary queue (and optionally the
/// secondary FIFO queue for dual-queue mode), handling lazy h-evaluation.
///
/// Returns `(Some(plan), rank0)` where `rank0` is the plan's primary rank
/// component (used as the lazy proxy for its children), or `(None, 0.0)` if
/// all queues are empty.
///
/// Lazy plans: their rank is a proxy; the real h is computed here. If the real
/// rank is finite the plan is re-pushed with the correct rank (not expanded
/// this call). Dead-end plans (real rank = ∞) are silently dropped. Neither
/// case counts as a visited plan.
#[allow(clippy::too_many_arguments)]
fn pop_next(
    primary: &mut PlanQueue,
    mut secondary: Option<&mut PlanQueue>,
    ctx: &SearchContext,
    is_lazy: bool,
    is_gbfs: bool,
    is_dual: bool,
    is_alt: bool,
    boost_budget: &mut usize,
    expand_count: &mut usize,
) -> (Option<Rc<Plan>>, RankTerm) {
    // ALT: strict 1:1 alternation between the A*-ordered primary queue and the
    // h-ordered secondary queue. The queue is chosen once per call (i.e. per
    // expansion) so skipping stale entries inside the loop below does not
    // perturb the alternation. Odd expansions pop the A* queue, even the GBFS
    // queue.
    let alt_use_secondary = is_alt && {
        *expand_count += 1;
        (*expand_count).is_multiple_of(2)
    };
    loop {
        // A lazy pop can evaluate many dead ends without an expansion. Keep
        // the deadline effective while draining that queue too.
        if ctx
            .params
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            return (None, RankTerm::ZERO);
        }
        // In dual-queue mode, decide which queue to pop from.
        let use_secondary = alt_use_secondary
            || (is_dual && *boost_budget == 0 && {
                *expand_count += 1;
                (*expand_count).is_multiple_of(3) // pop secondary every 3rd expansion (2:1 ratio)
            });

        let q = if use_secondary {
            if let Some(sec) = secondary.as_deref_mut() {
                sec.pop().or_else(|| primary.pop())
            } else {
                primary.pop()
            }
        } else if is_alt {
            // Both queues hold the same plans (modulo stale entries), so fall
            // back to the secondary queue when the primary drains first.
            primary
                .pop()
                .or_else(|| secondary.as_deref_mut().and_then(|sec| sec.pop()))
        } else {
            primary.pop()
        };

        let q = match q {
            Some(q) => q,
            None => return (None, RankTerm::ZERO),
        };

        // Skip plans already expanded (stale secondary-queue duplicates).
        if (is_dual || is_alt) && q.plan.expanded.get() {
            continue;
        }

        if !is_lazy || !q.is_lazy {
            let r0 = q.rank.primary(q.plan.id.get());
            return (Some(q.plan), r0);
        }

        // The registry may still describe a different branch of the queue.
        ctx.register_plan(&q.plan);
        // Lazy: compute the real rank now.
        let real_rank = if is_gbfs {
            q.plan.queue_rank_gbfs(ctx)
        } else {
            q.plan.queue_rank(ctx)
        };
        if real_rank.primary(q.plan.id.get()).is_finite() {
            primary.push(QueuedPlan {
                plan: q.plan,
                rank: real_rank,
                is_lazy: false,
            });
        }
        // Do not expand; loop to pop the next candidate.
    }
}

/// Whether an opt-in pruning rule discards this refinement.
///
/// The rules are checked cheapest first, so an expensive one only runs on plans
/// the cheap ones kept. Each is sound on its own terms; see `crate::pruning`.
///
/// `parent` is the plan `plan` was refined from. `cutset` reads it to extend
/// the parent's ground facts instead of resolving the whole plan again.
fn discarded_by_pruning(ctx: &SearchContext, parent: Option<&Plan>, plan: &Plan) -> bool {
    let options = ctx.params.prune;
    if options.params && violates_parameter_domains(ctx, plan) {
        return true;
    }
    if options.cutset || options.symbolic {
        let mutexes = ctx.lifted_mutexes();
        let discard = (options.symbolic || crate::cutset::lifted::may_apply(plan, &mutexes))
            && crate::cutset::lifted::has_inconsistent_cutset(ctx, plan, &mutexes, parent);
        // The incremental rule must discard exactly what the one-pass form it
        // replaced discarded: a verdict gained is a refinable plan thrown away,
        // and a verdict lost is pruning quietly switched off. Under test every
        // generated node is put to both.
        #[cfg(test)]
        {
            let reference = crate::cutset::lifted::may_apply(plan, &mutexes)
                && crate::cutset::lifted::reference::has_inconsistent_cutset(plan, &mutexes);
            if options.symbolic {
                assert!(
                    !reference || discard,
                    "symbolic cutsets lost a ground conflict"
                );
            } else {
                assert_eq!(discard, reference, "incremental cutset state diverged");
            }
        }
        if discard {
            return true;
        }
    }
    if options.minimality && crate::minimality::prunable(plan) {
        return true;
    }
    if options.recursion && crate::opgraph::prunable(ctx, plan) {
        return true;
    }
    false
}

/// Whether parameter domains rule out a threat's unifier
/// (Gerevini & Schubert, JAIR 5, 1996, §5).
///
/// Reject a parameter/object equality outside the parameter's domain or a
/// parameter/parameter equality whose domains are disjoint.
pub(crate) fn threat_unifier_impossible(ctx: &SearchContext, unifier: &[Binding]) -> bool {
    if unifier.is_empty() {
        return false;
    }
    let domains = ctx.param_domains();
    for binding in unifier {
        if !binding.equality {
            continue;
        }
        let Some((action, position)) = parameter_position(ctx, binding.var, binding.var_id) else {
            continue;
        };
        match binding.term {
            Term::Object(object) => {
                if !domains.permits(&action.name, position, object) {
                    return true;
                }
            }
            Term::Variable(other) => {
                let Some((other_action, other_position)) =
                    parameter_position(ctx, other, binding.term_id)
                else {
                    continue;
                };
                if !domains.positions_can_agree(
                    &action.name,
                    position,
                    &other_action.name,
                    other_position,
                ) {
                    return true;
                }
            }
        }
    }
    false
}

/// The action a step was instantiated from, and the index of `var` among its
/// parameters. `None` for a synthetic step, or a variable that is not one of the
/// action's own parameters (a `forall` instance variable, say).
fn parameter_position(
    ctx: &SearchContext,
    var: Variable,
    step_id: usize,
) -> Option<(Rc<StepAction>, usize)> {
    let action = ctx.step_action(step_id)?;
    if action.synthetic() {
        return None;
    }
    let position = action.parameters.iter().position(|p| *p == var)?;
    Some((action, position))
}

/// Whether any step of the plan binds a parameter to an object outside the
/// constants that can reach it (Gerevini & Schubert 1996).
///
/// Every step is checked, not only the newest: a binding added anywhere in the
/// plan — by a link, or by a separation — can be what first pins an older
/// step's parameter to an impossible object.
fn violates_parameter_domains(ctx: &SearchContext, plan: &Plan) -> bool {
    let domains = ctx.param_domains();
    for step in chain::iter(&plan.steps) {
        let action = &step.action;
        if action.synthetic() {
            continue;
        }
        // A ground step carries its arguments directly.
        if !action.arguments.is_empty() {
            if !domains.permits_arguments(&action.name, &action.arguments) {
                return true;
            }
            continue;
        }
        for (position, variable) in action.parameters.iter().enumerate() {
            if let Term::Object(object) = plan.bindings.binding(Term::Variable(*variable), step.id)
            {
                if !domains.permits(&action.name, position, object) {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether some open condition introduced by `child`'s newly added step is
/// relaxed-unreachable under `child`'s bindings. Such a child can never be
/// completed: this is the same ∞-value that would make an eager rank discard
/// it, checked over only the new step's conditions (not the full open-condition
/// list) so it stays much cheaper than a full h evaluation.
///
/// Refinements that add no step (reuse, separation, ordering) return false —
/// their open conditions were already checked when first introduced. Binding
/// changes can in principle turn an *old* open condition unreachable; those
/// dead ends are still caught at pop time by the real h evaluation.
fn has_unreachable_new_open_cond(ctx: &SearchContext, parent: &Plan, child: &Plan) -> bool {
    if child.num_steps() <= parent.num_steps() {
        return false;
    }
    let Some(new_step) = chain::iter(&child.steps).next() else {
        return false;
    };
    let new_step_id = new_step.id;
    let pg = ctx.planning_graph();
    let type_ctx = ctx.type_ctx();
    let mut unreachable = false;
    for oc in chain::iter(child.open_conds()) {
        if oc.step_id != new_step_id {
            continue;
        }
        let (v, _) = crate::planning_graph::shared_formula_value(
            &pg,
            &ctx.domain.predicates,
            &type_ctx,
            child,
            &oc.condition,
            oc.step_id,
            false,
        );
        if v.infinite() {
            unreachable = true;
            break;
        }
    }
    // Don't let a parked (or discarded) child retain its bindings lookup
    // index, mirroring `Plan::rank`.
    child.bindings.clear_index();
    unreachable
}

/// Like [`plan`], but also returns the [`SearchStats`] gathered during the
/// search. `plan` delegates here, so the two never diverge.
pub fn plan_with_stats(ctx: &SearchContext) -> (Outcome, SearchStats) {
    plan_impl(ctx, None)
}

fn plan_impl(
    ctx: &SearchContext,
    mut progress: Option<&mut dyn FnMut(SearchProgress)>,
) -> (Outcome, SearchStats) {
    let search_started = Instant::now();
    let mut progress_memory = crate::memory::ProgressMemory::default();
    let n_orders = ctx.params.flaw_orders.len();
    let inf = RankTerm::INFINITY;

    let initial_plan = match Plan::make_initial_plan(ctx) {
        Some(p) => p,
        None => return (Outcome::NoSolution, SearchStats::default()),
    };
    initial_plan.id.set(0);

    // Algorithm flags derived once.
    let alg = ctx.params.search_algorithm;
    let is_ida = alg == SearchAlgorithm::Ida;
    let is_bfs = alg == SearchAlgorithm::Bfs;
    let is_gbfs = matches!(
        alg,
        SearchAlgorithm::Gbfs | SearchAlgorithm::LazyGbfs | SearchAlgorithm::LazyGbfsDual
    );
    let is_lazy = matches!(
        alg,
        SearchAlgorithm::LazyGbfs | SearchAlgorithm::LazyGbfsDual
    );
    let is_dual = alg == SearchAlgorithm::LazyGbfsDual;
    // ALT: eager dual-queue alternation. Children are ranked under both the A*
    // ordering (primary queue) and the GBFS ordering (secondary queue);
    // expansions strictly alternate 1:1 between the two queues.
    let is_alt = alg == SearchAlgorithm::Alt;
    // Lazy modes skip ranking at generation time, so dead-end children are only
    // detected (and dropped) when popped, after paying a queue slot and a full
    // h evaluation. When a planning-graph heuristic is active, check just the
    // refinement's *new* open conditions for relaxed reachability at generation
    // time instead. Eager modes already get this from the ∞-rank discard.
    let prune_unreachable = is_lazy && ctx.params.heuristic.needs_planning_graph();
    let prune_options = ctx.params.prune;

    // One pending-plan queue and generated-plan counter per flaw order.
    let single_score = is_bfs || (!is_gbfs && ctx.params.heuristic.score_queue());
    let mut queues: Vec<PlanQueue> = (0..n_orders)
        .map(|_| PlanQueue::new(single_score))
        .collect();
    // Secondary queues (only allocated for dual-queue modes): FIFO for
    // LGBFS-D, h-ordered (GBFS rank) for ALT.
    let mut secondary_queues: Vec<PlanQueue> = if is_dual || is_alt {
        (0..n_orders).map(|_| PlanQueue::new(false)).collect()
    } else {
        Vec::new()
    };

    // Dual-queue boost state.
    let mut best_h = inf;
    let mut boost_budget: usize = 0;
    let mut expand_count: usize = 0; // for 2:1 primary:secondary ratio

    let mut generated_plans: Vec<usize> = vec![0; n_orders];
    let mut num_generated_plans: usize = 0;
    let mut num_visited_plans: usize = 0;
    let mut max_steps: usize = 0;
    let mut max_open_conditions: usize = 0;
    let mut max_threats: usize = 0;
    let mut max_queued: usize = 0;
    let mut bound = crate::memory::OpenListBound::new(ctx.params);
    let mut stop = crate::memory::SearchStop::new(ctx.params);
    let mut num_dropped: usize = 0;
    // Which budget ended the search, if one did. A stop is a restart, not a
    // prune: the node it stopped at is still in the queue, and nothing has
    // been discarded.
    let mut stopped: Option<crate::memory::StopReason> = None;
    let stats = std::env::var_os("POTOROO_STATS").is_some();

    // The stop is consulted wherever the loop takes another plan off a queue,
    // not only where it expands one: a complete plan that cannot be
    // instantiated pops its successor and goes round again without expanding
    // anything, and a search that spends its whole budget on such a run must
    // still honour it.
    macro_rules! stop_expired {
        () => {
            match stop.as_mut() {
                Some(stop) => stop.expired(num_visited_plans),
                None => None,
            }
        };
    }

    let mut current_flaw_order: usize = 0;
    let mut flaw_orders_left: usize = n_orders;
    let mut next_switch: usize = 1000;

    // The rank[0] of the plan currently being expanded. Used as the lazy proxy
    // for its children in lazy-evaluation modes.
    let mut current_rank0 = RankTerm::ZERO;

    let mut current_plan: Option<Rc<Plan>> = Some(initial_plan.clone());
    generated_plans[current_flaw_order] += 1;
    num_generated_plans += 1;
    // Whether any flaw order exhausted its search limit (vs. ran out of plans).
    let mut limit_reached = false;

    let mut f_limit = if is_ida {
        initial_plan.queue_rank(ctx).primary(initial_plan.id.get())
    } else {
        inf
    };

    loop {
        let mut next_f_limit = inf;
        while let Some(plan) = current_plan.clone() {
            ctx.register_plan(&plan);
            if plan.complete() {
                // This applies to the initial plan and to ground actions too:
                // quantified goals/preconditions can still leave witnesses.
                if is_dual || is_alt {
                    plan.expanded.set(true);
                }
                if let Some(inst) = step_instantiation(ctx, &plan)
                    .filter(|inst| crate::validate::is_executable_solution(inst, ctx).is_ok())
                {
                    if inst.cost == plan.cost {
                        current_plan = Some(inst);
                        break;
                    }
                    // A schema cost is a lower bound until every argument is
                    // known. Requeue under this algorithm's actual ordering.
                    let (rank, secondary_rank) = if is_bfs {
                        (Rank::bfs(inst.num_steps(), inst.id.get()), None)
                    } else if is_gbfs {
                        (inst.queue_rank_gbfs(ctx), None)
                    } else if is_alt {
                        let (a, g) = inst.queue_ranks(ctx);
                        (a, Some(g))
                    } else {
                        (inst.queue_rank(ctx), None)
                    };
                    let primary = rank.primary(inst.id.get());
                    if primary.is_finite() {
                        if is_ida && primary > f_limit {
                            next_f_limit = next_f_limit.min(primary);
                        } else {
                            if is_dual || is_alt {
                                secondary_queues[current_flaw_order].push(QueuedPlan {
                                    plan: inst.clone(),
                                    rank: secondary_rank
                                        .unwrap_or_else(|| Rank::fifo(inst.id.get())),
                                    is_lazy: false,
                                });
                            }
                            queues[current_flaw_order].push(QueuedPlan {
                                plan: inst,
                                rank,
                                is_lazy: false,
                            });
                            num_generated_plans += 1;
                        }
                    }
                } else {
                    eprintln!("UNINSTANTIABLE");
                }
                if let Some(reason) = stop_expired!() {
                    stopped = Some(reason);
                    current_plan = None;
                    break;
                }
                (current_plan, current_rank0) = pop_next(
                    &mut queues[current_flaw_order],
                    if is_dual || is_alt {
                        Some(&mut secondary_queues[current_flaw_order])
                    } else {
                        None
                    },
                    ctx,
                    is_lazy,
                    is_gbfs,
                    is_dual,
                    is_alt,
                    &mut boost_budget,
                    &mut expand_count,
                );
                continue;
            }
            if let Some(reason) = stop_expired!() {
                stopped = Some(reason);
                break;
            }
            num_visited_plans += 1;
            max_steps = max_steps.max(plan.num_steps());
            max_open_conditions = max_open_conditions.max(plan.num_open_conds());
            max_threats = max_threats.max(plan.num_unsafes());
            if is_dual || is_alt {
                plan.expanded.set(true);
            }
            if is_dual {
                // Update boost when this plan's h improves the incumbent.
                if current_rank0 < best_h {
                    best_h = current_rank0;
                    boost_budget = boost_budget.saturating_add(10);
                }
                boost_budget = boost_budget.saturating_sub(1);
            }
            // Refine the current plan under the current flaw order.
            let mut refinements: Vec<Rc<Plan>> = Vec::new();
            plan.refinements_with(ctx, current_flaw_order, &mut refinements);

            let cfo = current_flaw_order;
            // Reconstruct non-singleton domains once per expansion, lazily.
            // Children share this temporary cache; no queued plan retains it.
            // With just one affected child, filter that child directly instead
            // of paying to reconstruct the parent's domains as well.
            let share_joint_parent = prune_options.joint
                && refinements
                    .iter()
                    .filter(|child| {
                        child.num_steps != plan.num_steps
                            || !Rc::ptr_eq(&child.bindings, &plan.bindings)
                    })
                    .take(2)
                    .count()
                    > 1;
            let mut joint_parent = None;
            for mut new_plan in refinements {
                // N.B. id must be set before rank is computed (rank uses serial_no).
                new_plan.id.set(num_generated_plans);
                // Siblings share step ids, so claim the map before this child's
                // variables are typed by anything below.
                ctx.register_newest_step(&new_plan, plan.num_steps);

                // Ordering-only refinements preserve already-propagated
                // bindings and action domains. Everything else can constrain
                // an older step through a shared variable.
                if prune_options.joint
                    && (new_plan.num_steps != plan.num_steps
                        || !Rc::ptr_eq(&new_plan.bindings, &plan.bindings))
                {
                    let parent_domains = joint_parent.get_or_insert_with(|| {
                        share_joint_parent
                            .then(|| crate::joint_domains::prepare(ctx, &plan))
                            .flatten()
                    });
                    let Some(bindings) = crate::joint_domains::propagate_incremental(
                        ctx,
                        &new_plan,
                        parent_domains.as_ref(),
                    ) else {
                        ctx.pruned.set(ctx.pruned.get() + 1);
                        continue;
                    };
                    new_plan = new_plan.with_bindings(bindings);
                }

                // Opt-in literature pruning rules (`-p`). Each discards a plan
                // it has proved unrefinable or provably non-minimal; all are
                // off unless asked for. See `crate::pruning`.
                if prune_options.any() && discarded_by_pruning(ctx, Some(&plan), &new_plan) {
                    ctx.pruned.set(ctx.pruned.get() + 1);
                    continue;
                }

                // ALT: GBFS-ordered rank from the shared evaluation, consumed
                // by the secondary-queue push below.
                let mut alt_gbfs_rank: Option<Rank> = None;

                // Compute rank and determine whether to push eagerly or lazily.
                let (rank, is_lazy_push) = if is_bfs {
                    // BFS: rank by step count, then plan id (FIFO tiebreak).
                    (Rank::bfs(new_plan.num_steps(), new_plan.id.get()), false)
                } else if is_lazy {
                    if prune_unreachable && has_unreachable_new_open_cond(ctx, &plan, &new_plan) {
                        ctx.pruned.set(ctx.pruned.get() + 1);
                        continue;
                    }
                    // Use the parent's rank[0] as a lazy h estimate.
                    // Break ties by fewer flaws, then newer plans (LIFO).
                    (
                        Rank::lazy_proxy(
                            current_rank0,
                            new_plan.num_open_conds(),
                            new_plan.id.get(),
                        ),
                        true,
                    )
                } else if is_gbfs {
                    (new_plan.queue_rank_gbfs(ctx), false)
                } else if is_alt {
                    // ALT queues the child under both orderings; one shared
                    // evaluation produces the A* rank (primary queue) and the
                    // GBFS rank (secondary queue, pushed below).
                    let (a_rank, g_rank) = new_plan.queue_ranks(ctx);
                    alt_gbfs_rank = Some(g_rank);
                    (a_rank, false)
                } else {
                    (new_plan.queue_rank(ctx), false)
                };

                let primary = rank.primary(new_plan.id.get());
                if primary.is_finite() && generated_plans[cfo] < ctx.params.search_limits[cfo] {
                    if is_ida && primary > f_limit {
                        next_f_limit = next_f_limit.min(primary);
                        continue;
                    }
                    if is_dual {
                        // Secondary queue: pure FIFO ordered by plan id.
                        secondary_queues[cfo].push(QueuedPlan {
                            plan: new_plan.clone(),
                            rank: Rank::fifo(new_plan.id.get()),
                            is_lazy: is_lazy_push,
                        });
                    } else if is_alt {
                        // ALT secondary queue: the GBFS (h-ordered) rank from
                        // the shared evaluation above.
                        secondary_queues[cfo].push(QueuedPlan {
                            plan: new_plan.clone(),
                            rank: alt_gbfs_rank
                                .take()
                                .expect("ALT child ranked without GBFS rank"),
                            is_lazy: false,
                        });
                    }
                    queues[cfo].push(QueuedPlan {
                        plan: new_plan,
                        rank,
                        is_lazy: is_lazy_push,
                    });
                    generated_plans[cfo] += 1;
                    num_generated_plans += 1;
                }
            }

            let queued = queues.iter().map(PlanQueue::len).sum();
            max_queued = max_queued.max(queued);
            if let Some(bound) = bound.as_mut() {
                if let Some(keep) = bound.trim_target(num_generated_plans, queued) {
                    num_dropped += PlanQueue::trim_all(&mut queues, keep);
                    PlanQueue::trim_all(&mut secondary_queues, keep);
                }
            }
            if let Some(report) = progress.as_deref_mut() {
                let elapsed = search_started.elapsed();
                report(SearchProgress {
                    elapsed,
                    nodes_generated: num_generated_plans,
                    nodes_visited: num_visited_plans,
                    queued,
                    h_evals: ctx.h_evals.get(),
                    h_eval_ms: ctx.h_eval_nanos.get() / 1_000_000,
                    pruned: ctx.pruned.get(),
                    dropped: num_dropped,
                    resident_kb: progress_memory.sample(elapsed),
                    current_steps: plan.num_steps(),
                    current_open_conditions: plan.num_open_conds(),
                    current_threats: plan.num_unsafes(),
                    flaw_order: current_flaw_order,
                });
            }

            // Time to switch flaw orders? (limit reached, or this order has had
            // its turn of `next_switch` generated plans).
            let order_limit_reached =
                generated_plans[current_flaw_order] >= ctx.params.search_limits[current_flaw_order];
            if order_limit_reached || generated_plans[current_flaw_order] >= next_switch {
                if order_limit_reached {
                    limit_reached = true;
                    flaw_orders_left = flaw_orders_left.saturating_sub(1);
                    queues[current_flaw_order].clear();
                    if is_dual || is_alt {
                        secondary_queues[current_flaw_order].clear();
                    }
                }
                if flaw_orders_left > 0 {
                    loop {
                        current_flaw_order += 1;
                        if current_flaw_order >= n_orders {
                            current_flaw_order = 0;
                            next_switch = next_switch.saturating_mul(2);
                        }
                        if generated_plans[current_flaw_order]
                            < ctx.params.search_limits[current_flaw_order]
                        {
                            break;
                        }
                    }
                }
            }

            if flaw_orders_left > 0 {
                if generated_plans[current_flaw_order] == 0 {
                    // First visit to this flaw order: start from the initial plan.
                    current_plan = Some(initial_plan.clone());
                    current_rank0 = RankTerm::ZERO;
                    generated_plans[current_flaw_order] += 1;
                    num_generated_plans += 1;
                } else {
                    (current_plan, current_rank0) = pop_next(
                        &mut queues[current_flaw_order],
                        if is_dual || is_alt {
                            Some(&mut secondary_queues[current_flaw_order])
                        } else {
                            None
                        },
                        ctx,
                        is_lazy,
                        is_gbfs,
                        is_dual,
                        is_alt,
                        &mut boost_budget,
                        &mut expand_count,
                    );
                }
            } else {
                if next_f_limit != inf {
                    current_plan = None;
                }
                break;
            }
        }

        if current_plan.is_none() && stopped.is_none() {
            stopped = stop_expired!();
        }
        if stopped.is_some() {
            break;
        }
        if matches!(&current_plan, Some(p) if p.complete()) {
            break;
        }
        f_limit = next_f_limit;
        if f_limit != inf {
            // Restart the IDA* search with the relaxed f-limit.
            current_plan = Some(initial_plan.clone());
            current_rank0 = RankTerm::ZERO;
        } else {
            break;
        }
    }

    if stats {
        eprintln!("Plans generated: {num_generated_plans}\nPlans visited: {num_visited_plans}");
    }

    let search_stats = SearchStats {
        nodes_generated: num_generated_plans,
        nodes_visited: num_visited_plans,
        h_evals: ctx.h_evals.get(),
        h_eval_ms: ctx.h_eval_nanos.get() / 1_000_000,
        pruned: ctx.pruned.get(),
        max_steps,
        max_open_conditions,
        max_threats,
        max_queued,
        dropped: num_dropped,
        stopped,
    };
    let outcome = match current_plan {
        Some(p) if p.complete() => {
            // Independent correctness oracle: recompute the POCL solution
            // invariants (Definition 1) rather than trusting the planner's own
            // flaw bookkeeping. Catches silently-emitted invalid plans, the
            // historical bug class here. Debug-only so release search is unaffected.
            debug_assert!(
                match crate::validate::is_valid_solution(&p, ctx) {
                    Ok(()) => true,
                    Err(e) => {
                        eprintln!("INVALID SOLUTION emitted by search: {e}");
                        false
                    }
                },
                "search::plan returned a plan that is not a valid POCL solution"
            );
            Outcome::Solved(p)
        }
        // Queues emptied by an open-list bound say nothing about solvability,
        // and neither does a search stopped part-way for time or memory.
        _ if stopped.is_some() || limit_reached || num_dropped > 0 => Outcome::LimitReached,
        _ => Outcome::NoSolution,
    };
    (outcome, search_stats)
}

/// The plan's cost with every parameterised step priced by the objects its
/// parameters are actually bound to, rather than by the schema's
/// minimum-over-instances bound.
///
/// A lifted step is added to a plan before its arguments are fully bound, so a
/// cost that depends on those arguments can only be bounded from below at that
/// point. Once the plan is complete and instantiated every argument is known,
/// and this recovers the real cost.
fn exact_plan_cost(ctx: &SearchContext, plan: &Plan, bindings: &Bindings) -> usize {
    let mut total: usize = 0;
    for step in chain::iter(&plan.steps) {
        if step.id == INIT_ID || step.id == GOAL_ID {
            continue;
        }
        total = total.saturating_add(exact_step_cost(ctx, bindings, step));
    }
    total
}

/// One step's cost, resolved through the plan's bindings where the schema's
/// number is only a bound. Falls back to the recorded cost whenever the step is
/// already ground, the schema has no parameterised cost, or a parameter is
/// still unbound.
fn exact_step_cost(ctx: &SearchContext, bindings: &Bindings, step: &crate::plan::Step) -> usize {
    let recorded = ctx.action_cost(&step.action);
    if !step.action.arguments.is_empty() || step.action.parameters.is_empty() {
        return recorded;
    }
    let Some(schema) = ctx.domain.find_action(&step.action.name) else {
        return recorded;
    };
    if schema.cost_specs.iter().all(|s| s.is_argument_free()) {
        return recorded;
    }
    let mut arguments = Vec::with_capacity(step.action.parameters.len());
    for &v in &step.action.parameters {
        match bindings.binding(Term::Variable(v), step.id) {
            Term::Object(o) => arguments.push(o),
            Term::Variable(_) => return recorded,
        }
    }
    match schema.instance_cost(&arguments, &ctx.cost_values) {
        Some(exact) => {
            if ctx.problem.metric == Some(Metric::MinimizeTotalCost) {
                ctx.params.action_cost.resolve(exact)
            } else {
                recorded
            }
        }
        None => recorded,
    }
}

/// Whether any schema prices an action by a function of its parameters, so a
/// complete plan's cost has to be recomputed once its steps are bound.
fn has_parameterised_costs(ctx: &SearchContext) -> bool {
    ctx.problem.metric == Some(Metric::MinimizeTotalCost)
        && ctx
            .domain
            .actions
            .iter()
            .any(|a| a.cost_specs.iter().any(|s| !s.is_argument_free()))
}

/// Returns a fully-instantiated copy of a complete plan, or `None` if its steps
/// cannot all be ground consistently.
fn step_instantiation(ctx: &SearchContext, plan: &Rc<Plan>) -> Option<Rc<Plan>> {
    let (bindings, cost) = instantiate_steps(ctx, plan)?;
    if Rc::ptr_eq(&bindings, &plan.bindings) && cost == plan.cost {
        return Some(plan.clone());
    }
    Some(Rc::new(Plan {
        steps: plan.steps.clone(),
        num_steps: plan.num_steps,
        cost,
        links: plan.links.clone(),
        num_links: plan.num_links,
        orderings: plan.orderings.clone(),
        bindings,
        unsafes: None,
        num_unsafes: 0,
        open_conds: None,
        num_open_conds: 0,
        id: std::cell::Cell::new(plan.id.get()),
        expanded: std::cell::Cell::new(false),
    }))
}

/// Bind action parameters and all constrained witnesses. With parameterised
/// costs, keep the cheapest consistent grounding rather than the first tuple.
fn instantiate_steps(ctx: &SearchContext, plan: &Plan) -> Option<(Rc<Bindings>, usize)> {
    enum Pending {
        Visit(usize, Rc<Bindings>),
        Choices(usize, Rc<Bindings>, std::vec::IntoIter<Object>),
    }
    let mut variables = Vec::new();
    for step in chain::iter(&plan.steps) {
        variables.extend(step.action.parameters.iter().map(|&v| (v, step.id)));
    }
    variables.extend(plan.bindings.constrained_variables());
    variables.retain(|&(v, id)| {
        matches!(
            plan.bindings.binding(Term::Variable(v), id),
            Term::Variable(_)
        )
    });
    // Preserve parameter order, then remove duplicate witness entries.
    let mut seen = std::collections::HashSet::new();
    variables.retain(|v| seen.insert(*v));
    let price = has_parameterised_costs(ctx);
    let mut best: Option<(Rc<Bindings>, usize)> = None;
    let mut pending = vec![Pending::Visit(0, plan.bindings.clone())];
    while let Some(frame) = pending.pop() {
        if ctx
            .params
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            return None;
        }
        // Materialize one choice at a time. Pushing every bound sibling here
        // would allocate an entire object domain even when the first choice
        // immediately gives a solution.
        let (mut index, bindings) = match frame {
            Pending::Visit(index, bindings) => (index, bindings),
            Pending::Choices(index, bindings, mut objects) => {
                if let Some(object) = objects.next() {
                    let (variable, step_id) = variables[index];
                    let constraint = Binding::new(variable, step_id, Term::Object(object), 0, true);
                    let bound = bindings.add(&ctx.type_ctx(), &[constraint], false);
                    pending.push(Pending::Choices(index, bindings, objects));
                    if let Some(bound) = bound {
                        pending.push(Pending::Visit(index + 1, bound));
                    }
                }
                continue;
            }
        };
        while index < variables.len()
            && matches!(
                bindings.binding(Term::Variable(variables[index].0), variables[index].1),
                Term::Object(_)
            )
        {
            index += 1;
        }
        if index == variables.len() {
            let cost = if price {
                exact_plan_cost(ctx, plan, &bindings)
            } else {
                plan.cost
            };
            if best.as_ref().is_none_or(|(_, old)| cost < *old) {
                best = Some((bindings, cost));
            }
            // The committed cost is a lower bound on all its groundings.
            if !price || cost == plan.cost {
                break;
            }
            continue;
        }
        let (variable, step_id) = variables[index];
        let objects = ctx.compatible_objects(ctx.var_type(variable, step_id));
        pending.push(Pending::Choices(index, bindings, objects.into_iter()));
    }
    best
}

/// Formats the plan body: the problem header comment, then the scheduled step
/// lines.
pub fn format_plan_body(ctx: &SearchContext, plan: &Plan) -> String {
    let steps = format_steps(ctx, plan);
    if steps.is_empty() {
        format!(";{}", ctx.problem.name)
    } else {
        format!(";{}\n{}", ctx.problem.name, steps)
    }
}

/// Formats just the step lines (no `;name` header): one `START:(action args...)`
/// line per real step in scheduled order. Steps whose action name begins with
/// `<` (or is empty) are skipped.
pub fn format_steps(ctx: &SearchContext, plan: &Plan) -> String {
    let (start_times, _makespan) = plan.orderings.schedule();
    // Collect real steps with their start times.
    let mut ordered: Vec<(&crate::plan::Step, f32)> = Vec::new();
    for s in chain::iter(&plan.steps) {
        if s.id == INIT_ID || s.id == GOAL_ID {
            continue;
        }
        let t = start_times.get(&s.id).copied().unwrap_or(0.0);
        ordered.push((s, t));
    }
    // Stable sort by start time (matches std::stable behaviour closely enough;
    // ties retain chain order which the C++ `sort` does not guarantee, but for
    // the classical totally-ordered solutions there are no ties).
    ordered.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap_or(CmpOrdering::Equal));

    let mut lines: Vec<String> = Vec::new();
    for (s, t) in ordered {
        if s.action.synthetic() {
            continue;
        }
        lines.push(format!("{}:{}", format_float(t), format_step(ctx, plan, s)));
    }
    lines.join("\n")
}

fn format_step(ctx: &SearchContext, plan: &Plan, step: &crate::plan::Step) -> String {
    let mut s = String::new();
    s.push('(');
    s.push_str(&step.action.name);
    if !step.action.arguments.is_empty() {
        // Ground action: print arguments directly.
        for &obj in &step.action.arguments {
            s.push(' ');
            s.push_str(object_name(ctx, obj));
        }
    } else {
        // Lifted action: print each parameter's bound object.
        for &v in &step.action.parameters {
            s.push(' ');
            let t = plan.bindings.binding(Term::Variable(v), step.id);
            match t {
                Term::Object(o) => s.push_str(object_name(ctx, o)),
                Term::Variable(_) => s.push('?'),
            }
        }
    }
    s.push(')');
    s
}

fn object_name<'a>(ctx: &'a SearchContext, o: Object) -> &'a str {
    ctx.problem
        .objects
        .object_name(Some(&ctx.domain.constants), o)
}

/// Formats a float the way C++ `ostream << float` does: integers without a
/// decimal point.
fn format_float(f: f32) -> String {
    if f.fract() == 0.0 {
        format!("{}", f as i64)
    } else {
        format!("{f}")
    }
}

#[cfg(test)]
mod review_tests {
    use super::*;
    use crate::heuristics::Heuristic;
    use crate::parser::{lower_domain, lower_problem, read_pddl, ParsedUnit};

    #[test]
    fn ground_effect_sharing_preserves_guards_timing_and_multiplicity() {
        use crate::effect::EffectTime;
        let atom = Atom {
            predicate: crate::predicates::Predicate(0),
            terms: vec![Term::Object(Object(0))],
        };
        let plain = Effect::new(Literal::Atom(atom.clone()));
        let mut guarded = plain.clone();
        guarded.condition = Rc::new(Formula::Atom(atom.clone()));
        let mut strengthened = plain.clone();
        strengthened.link_condition = Rc::new(Formula::False);
        let mut quantified = plain.clone();
        quantified.parameters = vec![Variable(0)];
        let mut variable = plain.clone();
        variable.literal = Literal::Atom(Atom {
            predicate: atom.predicate,
            terms: vec![Term::Variable(Variable(0))],
        });
        let mut early = plain.clone();
        early.when = EffectTime::AtStart;
        let negative = Effect::new(Literal::Negation(atom));
        let effects = [
            plain.clone(),
            plain,
            guarded,
            strengthened,
            quantified,
            variable,
            early,
            negative,
        ];
        let mut sharing = GroundActionSharing::default();
        let mut actions: Vec<_> = (0..2)
            .map(|i| StepAction {
                name: format!("a{i}"),
                parameters: Vec::new(),
                arguments: Vec::new(),
                precondition: Rc::new(Formula::True),
                effects: effects.iter().map(|e| Rc::new(e.clone())).collect(),
                cost: 1,
                var_types: vec![OBJECT],
            })
            .collect();
        for action in &mut actions {
            sharing.share(action);
        }
        drop(sharing);
        for action in &actions {
            assert_eq!(action.effects.len(), effects.len());
            assert!(Rc::ptr_eq(&action.effects[0], &action.effects[1]));
            for i in 2..effects.len() {
                assert!(!Rc::ptr_eq(&action.effects[0], &action.effects[i]));
            }
        }
        for i in 0..effects.len() {
            assert_eq!(
                Rc::ptr_eq(&actions[0].effects[i], &actions[1].effects[i]),
                matches!(i, 0 | 1 | 6 | 7)
            );
        }
    }

    #[test]
    fn shared_ground_literals_keep_duplicate_goal_occurrences_distinct() {
        let ParsedUnit::Domain(d) = read_pddl(
            "(define (domain shared) (:requirements :strips)
             (:predicates (ready ?x) (done ?x))
             (:action finish :parameters (?x ?y)
              :precondition (and (ready ?x) (ready ?y)) :effect (done ?x)))",
        )
        .unwrap() else {
            panic!("domain")
        };
        let domain = lower_domain(&d).unwrap();
        let ParsedUnit::Problem(p) = read_pddl(
            "(define (problem p) (:domain shared) (:objects a b)
             (:init (ready a) (ready b)) (:goal (done a)))",
        )
        .unwrap() else {
            panic!("problem")
        };
        let problem = lower_problem(&p, &domain).unwrap();
        let params = Parameters {
            ground_actions: true,
            ..Parameters::default()
        };
        let ctx = SearchContext::new(&domain, &problem, &params);
        let initial = Plan::make_initial_plan(&ctx).unwrap();
        let mut children = Vec::new();
        initial.refinements(&ctx, &mut children);
        let mut plan = children
            .into_iter()
            .find(|p| {
                let step = &p.steps.as_ref().unwrap().head;
                step.action.arguments[0] == step.action.arguments[1]
            })
            .expect("finish a a");
        let opens: Vec<_> = chain::iter(&plan.open_conds).collect();
        assert_eq!(opens.len(), 2);
        assert!(Rc::ptr_eq(&opens[0].condition, &opens[1].condition));
        assert_ne!(opens[0].occurrence, opens[1].occurrence);
        for remaining in [1, 0] {
            ctx.register_plan(&plan);
            let mut children = Vec::new();
            plan.refinements(&ctx, &mut children);
            assert_eq!(children.len(), 1);
            plan = children.pop().unwrap();
            assert_eq!(plan.num_open_conds, remaining);
        }
        assert!(plan.complete());
        crate::validate::is_valid_solution(&plan, &ctx).unwrap();
    }

    fn task() -> (Domain, Problem) {
        let ParsedUnit::Domain(d) = read_pddl(
            "(define (domain t) (:requirements :typing :strips)
            (:types item other) (:predicates (done))
            (:action first :parameters (?x - item) :precondition (and) :effect (done))
            (:action second :parameters (?x ?y - other) :precondition (and) :effect (done)))",
        )
        .unwrap() else {
            panic!("domain")
        };
        let domain = lower_domain(&d).unwrap();
        let ParsedUnit::Problem(p) = read_pddl(
            "(define (problem p) (:domain t)
            (:objects a - item b - other) (:init) (:goal (done)))",
        )
        .unwrap() else {
            panic!("problem")
        };
        let problem = lower_problem(&p, &domain).unwrap();
        (domain, problem)
    }

    #[test]
    fn cartesian_grounding_drops_instances_failing_a_static_precondition() {
        let read = |path: &str| read_pddl(&std::fs::read_to_string(path).unwrap()).unwrap();
        let ParsedUnit::Domain(d) = read("examples/ferry-domain.pddl") else {
            panic!("domain")
        };
        let domain = lower_domain(&d).unwrap();
        let ParsedUnit::Problem(p) = read("examples/test-ferry.pddl") else {
            panic!("problem")
        };
        let problem = lower_problem(&p, &domain).unwrap();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        // 3 schemas x 5^2 untyped tuples = 75; only board/debark(c1|c2, a|b)
        // and sail(a<->b) satisfy `auto`/`place`/`=`.
        assert_eq!(ctx.ground_actions().len(), 10);
    }

    #[test]
    fn reuse_ranges_preserve_exact_candidates_and_order_beyond_inline_cache() {
        for ground in [false, true] {
            let mut text =
                String::from("(define (domain reuse) (:constants a b) (:predicates (p ?x) (q ?x))");
            for i in 0..6 {
                let (parameters, term) = if ground { ("", "a") } else { ("?x", "?x") };
                text.push_str(&format!(
                    "(:action a{i} :parameters ({parameters}) :precondition (and)
                    :effect (and (p {term}) (q {term}) (not (p {term})) (p {term})))"
                ));
            }
            text.push(')');
            let ParsedUnit::Domain(parsed) = read_pddl(&text).unwrap() else {
                panic!()
            };
            let domain = lower_domain(&parsed).unwrap();
            let ParsedUnit::Problem(parsed) =
                read_pddl("(define (problem p) (:domain reuse) (:init (p b)) (:goal (p a)))")
                    .unwrap()
            else {
                panic!()
            };
            let problem = lower_problem(&parsed, &domain).unwrap();
            let params = Parameters::default();
            let ctx = SearchContext::new(&domain, &problem, &params);
            assert_eq!(ctx.achieves_atom.is_some(), ground);
            let mut actions = Vec::new();
            for (action, _) in ctx.achieves_pred.values().flatten() {
                if !actions.iter().any(|a| Rc::ptr_eq(a, action)) {
                    actions.push(action.clone());
                }
            }
            actions.push(ctx.goal_action.clone());
            // Equal schema contents with a different identity are not indexed.
            actions.push(Rc::new(schema_to_action(&domain.actions[0])));
            assert!(actions.len() > 4);
            let mut plan = Plan::make_initial_plan(&ctx).unwrap();
            let mutable = Rc::get_mut(&mut plan).unwrap();
            for (id, action) in actions.iter().cycle().take(24).enumerate() {
                mutable.steps = chain::cons(
                    crate::plan::Step {
                        id: id + 1,
                        action: action.clone(),
                    },
                    mutable.steps.clone(),
                );
                mutable.num_steps += 1;
            }
            let weak_steps = Rc::downgrade(plan.steps.as_ref().unwrap());
            for predicate in 0..domain.predicates.len() {
                for object in [Object(0), Object(1)] {
                    let atom = Atom {
                        predicate: crate::predicates::Predicate(predicate as u32),
                        terms: vec![Term::Object(object)],
                    };
                    for literal in [Literal::Atom(atom.clone()), Literal::Negation(atom)] {
                        let all = ctx.literal_achievers(&literal).unwrap_or(&[]);
                        let mut lookup = ctx.reuse_achievers((&literal).into());
                        let candidates = ctx.reuse_candidates(&plan, (&literal).into());
                        assert_eq!(candidates.is_none(), ground);
                        if let Some(candidates) = candidates {
                            let repeat = ctx.reuse_candidates(&plan, (&literal).into()).unwrap();
                            assert!(Rc::ptr_eq(&candidates, &repeat));
                            let expected: Vec<_> = chain::iter(&plan.steps)
                                .flat_map(|step| {
                                    all.iter()
                                        .filter(move |(action, _)| Rc::ptr_eq(action, &step.action))
                                        .map(move |(_, effect)| (step.id, *effect))
                                })
                                .collect();
                            let actual: Vec<_> = candidates
                                .iter()
                                .flat_map(|candidate| {
                                    all[candidate.effects.clone()]
                                        .iter()
                                        .map(move |(_, effect)| (candidate.step.id, *effect))
                                })
                                .collect();
                            assert_eq!(actual, expected);
                        }
                        for action in actions.iter().chain(actions.iter().rev()).cycle().take(50) {
                            let expected: Vec<_> = all
                                .iter()
                                .filter(|(a, _)| Rc::ptr_eq(a, action))
                                .map(|(_, index)| *index)
                                .collect();
                            let (entries, allocations) =
                                crate::alloc_test::allocations_during(|| lookup(action));
                            assert_eq!(allocations, 0);
                            let actual: Vec<_> = entries
                                .iter()
                                .filter(|(a, _)| Rc::ptr_eq(a, action))
                                .map(|(_, index)| *index)
                                .collect();
                            assert_eq!(actual, expected);
                        }
                    }
                }
            }
            if !ground {
                let literal = Literal::Atom(Atom {
                    predicate: crate::predicates::Predicate(0),
                    terms: vec![Term::Object(Object(0))],
                });
                let parent = ctx.reuse_candidates(&plan, (&literal).into()).unwrap();
                let action = ctx.literal_achievers(&literal).unwrap()[0].0.clone();
                let mut sibling = Plan::make_initial_plan(&ctx).unwrap();
                let mutable = Rc::get_mut(&mut sibling).unwrap();
                mutable.steps = chain::cons(
                    crate::plan::Step {
                        id: usize::MAX - 1,
                        action,
                    },
                    plan.steps.clone(),
                );
                mutable.num_steps = plan.num_steps + 1;
                let candidates = ctx.reuse_candidates(&sibling, (&literal).into()).unwrap();
                assert_eq!(candidates[0].step.id, usize::MAX - 1);
                assert_eq!(candidates.len(), parent.len() + 1);
                assert_eq!(
                    ctx.reuse_candidates(&plan, (&literal).into())
                        .unwrap()
                        .len(),
                    parent.len()
                );
                // Exceeding the scratch budget selects the original scan.
                let mut cache = ctx.reuse_candidates.borrow_mut();
                cache.buckets.clear();
                cache.entries = 4096;
                drop(cache);
                assert!(ctx.reuse_candidates(&plan, (&literal).into()).is_none());
            }
            drop(plan);
            assert!(
                weak_steps.upgrade().is_none(),
                "reuse candidates retain the step history"
            );
        }
    }

    #[test]
    fn step_registry_preserves_large_ids_and_sibling_types() {
        let (domain, problem) = task();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let first = Rc::new(schema_to_action(&domain.actions[0]));
        let second = Rc::new(schema_to_action(&domain.actions[1]));
        let ids = [1, 65535, 65536, usize::MAX - 1, GOAL_ID];
        for id in ids {
            ctx.register_step(id, &first);
        }
        for id in ids.into_iter().step_by(2) {
            ctx.register_step(id, &second);
        }
        for (i, id) in ids.into_iter().enumerate() {
            let action = if i % 2 == 0 { &second } else { &first };
            assert!(Rc::ptr_eq(&ctx.step_action(id).unwrap(), action));
            assert_eq!(ctx.var_type(Variable(0), id), action.var_types[0]);
        }
        assert!(ctx.step_action(2).is_none());
    }

    #[test]
    fn repeated_plan_registration_restores_overwritten_and_sibling_types() {
        let (domain, problem) = task();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let initial = Plan::make_initial_plan(&ctx).unwrap();
        ctx.register_plan(&initial);
        let mut children = Vec::new();
        initial.refinements(&ctx, &mut children);
        assert_eq!(children.len(), 2);
        for child in [&children[0], &children[1], &children[0]] {
            let action = &child.steps.as_ref().unwrap().head.action;
            ctx.register_plan(child);
            ctx.register_plan(child);
            assert!(Rc::ptr_eq(&ctx.step_action(1).unwrap(), action));
            // Tentative new-step registration leaves existing types intact.
            ctx.register_step(2, &ctx.goal_action);
            ctx.register_plan(child);
            assert!(Rc::ptr_eq(&ctx.step_action(1).unwrap(), action));
            // Direct edits at existing or synthetic IDs invalidate the cache.
            for id in [1, INIT_ID, GOAL_ID] {
                ctx.register_step(id, &ctx.goal_action);
                ctx.register_plan(child);
                let expected = match id {
                    INIT_ID => &ctx.init_action,
                    GOAL_ID => &ctx.goal_action,
                    _ => action,
                };
                assert!(Rc::ptr_eq(&ctx.step_action(id).unwrap(), expected));
            }
        }
    }

    #[test]
    fn link_literal_sharing_does_not_retain_conditions_or_literals() {
        let (domain, problem) = task();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let condition = domain.actions[0].effects[0].literal.to_formula();
        let literal = ctx.link_literal(&condition);
        let again = ctx.link_literal(&condition);
        assert!(Rc::ptr_eq(&literal, &again));
        assert_eq!(*literal, domain.actions[0].effects[0].literal);
        assert_eq!(Rc::strong_count(&condition), 1);
        let weak = Rc::downgrade(&literal);
        drop(literal);
        drop(again);
        assert!(
            weak.upgrade().is_none(),
            "cache must not retain literal data"
        );
        let replacement = ctx.link_literal(&condition);
        assert_eq!(*replacement, domain.actions[0].effects[0].literal);
        let weak = Rc::downgrade(&condition);
        drop(condition);
        assert!(
            weak.upgrade().is_none(),
            "cache must not retain formula data"
        );
    }

    #[test]
    fn fresh_variable_types_do_not_shift_with_a_siblings_parameter_count() {
        let (domain, problem) = task();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let first = Rc::new(schema_to_action(&domain.actions[0]));
        let second = Rc::new(schema_to_action(&domain.actions[1]));
        ctx.register_step(1, &first);
        let v1 = ctx.fresh_forall_var(1, first.var_types[0]);
        ctx.register_step(1, &second);
        let v2 = ctx.fresh_forall_var(1, second.var_types[0]);
        assert_ne!(v1, v2);
        for action in [&first, &second] {
            ctx.register_step(1, action);
            assert_eq!(ctx.var_type(v1, 1), first.var_types[0]);
            assert_eq!(ctx.var_type(v2, 1), second.var_types[0]);
        }
    }

    #[test]
    fn queue_rank_storage_does_not_allocate() {
        use crate::alloc_test::allocations_during;
        use std::hint::black_box;

        let (domain, problem) = task();
        let params = Parameters {
            // Exercise all six slots, including explicit and implicit ID tags.
            // Cheap terms isolate rank storage from heuristic workspace.
            heuristic: Heuristic::parse("OC/FIFO/LIFO/UC").unwrap(),
            ..Parameters::default()
        };
        let ctx = SearchContext::new(&domain, &problem, &params);
        let plan = Plan::make_initial_plan(&ctx).unwrap();
        plan.id.set(usize::MAX);
        let before = ctx.h_evals.get();
        let ((a, g), allocations) = allocations_during(|| black_box(plan.queue_ranks(&ctx)));
        assert_eq!(allocations, 0);
        assert_eq!(ctx.h_evals.get(), before + 1);
        let expected = [1.0, usize::MAX as f32, -(usize::MAX as f32), 0.0];
        assert_eq!(&*a, &expected);
        assert_eq!(&g[..4], &expected);
        assert_eq!(&g[4..], &[1.0, -(usize::MAX as f32)]);

        // The owned-vector API is a positive control for the allocation counter
        // and must retain the same numeric scores and evaluation accounting.
        let ((av, gv), allocations) = allocations_during(|| black_box(plan.rank_both(&ctx)));
        assert_eq!(allocations, 2);
        assert_eq!(ctx.h_evals.get(), before + 2);
        assert_eq!(&*a, av);
        assert_eq!(&*g, gv);

        for greedy in [false, true] {
            let (rank, allocations) = allocations_during(|| {
                black_box(if greedy {
                    plan.queue_rank_gbfs(&ctx)
                } else {
                    plan.queue_rank(&ctx)
                })
            });
            assert_eq!(allocations, 0);
            assert_eq!(&*rank, if greedy { &gv } else { &av });
        }
        assert_eq!(ctx.h_evals.get(), before + 4);
    }

    #[test]
    fn compact_score_queue_matches_general_heap_including_ties_and_pruning() {
        #[cfg(target_pointer_width = "64")]
        assert_eq!(std::mem::size_of::<ScoreQueuedPlan>(), 16);
        assert!(std::mem::size_of::<ScoreQueuedPlan>() < std::mem::size_of::<QueuedPlan>());
        let (domain, problem) = task();
        let params = Parameters::default();
        let ctx = SearchContext::new(&domain, &problem, &params);
        let scores = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            f32::NAN,
            f32::INFINITY,
            f32::NEG_INFINITY,
            0.25,
        ];
        for tie in 0..4 {
            for keep in [0, 1, 17, 128] {
                let mut compact = PlanQueue::new(true);
                let mut general = PlanQueue::new(false);
                for id in 0..128 {
                    let plan = Plan::make_initial_plan(&ctx).unwrap();
                    plan.id.set(usize::MAX - id);
                    let mut rank = Rank::from_slice(&[scores[(id * 13 + id / 7) % scores.len()]]);
                    match if tie == 3 { id % 3 } else { tie } {
                        1 => rank.push_fifo(plan.id.get()),
                        2 => rank.push_lifo(plan.id.get()),
                        _ => {}
                    }
                    compact.push(QueuedPlan {
                        plan: plan.clone(),
                        rank,
                        is_lazy: false,
                    });
                    general.push(QueuedPlan {
                        plan,
                        rank,
                        is_lazy: false,
                    });
                }
                assert_eq!(compact.prune(keep), general.prune(keep));
                while let Some(a) = compact.pop() {
                    let b = general.pop().unwrap();
                    assert_eq!(
                        a.plan.id.get(),
                        b.plan.id.get(),
                        "equal-rank heap order changed"
                    );
                    assert_eq!(
                        a.rank.score_queue_key().unwrap().0.to_bits(),
                        b.rank.score_queue_key().unwrap().0.to_bits()
                    );
                }
                assert!(general.pop().is_none());
            }
        }
    }

    #[test]
    fn queues_and_lazy_reranking_use_exact_plan_ids() {
        let (domain, problem) = task();
        for older in [1 << 24, usize::MAX - 1] {
            for (name, newest_first) in [
                ("OC/LIFO", true),
                ("OC/FIFO", false),
                ("LIFO/FIFO", true),
                ("FIFO/LIFO", false),
            ] {
                let params = Parameters {
                    heuristic: Heuristic::parse(name).unwrap(),
                    ..Parameters::default()
                };
                let ctx = SearchContext::new(&domain, &problem, &params);
                for (lazy, greedy) in [(false, false), (false, true), (true, true)] {
                    for ids in [[older, older + 1], [older + 1, older]] {
                        let mut queue = PlanQueue::new(false);
                        for id in ids {
                            let plan = Plan::make_initial_plan(&ctx).unwrap();
                            plan.id.set(id);
                            let rank = if lazy {
                                Rank::lazy_proxy(RankTerm::ZERO, plan.num_open_conds(), id)
                            } else if greedy {
                                plan.queue_rank_gbfs(&ctx)
                            } else {
                                plan.queue_rank(&ctx)
                            };
                            queue.push(QueuedPlan {
                                plan,
                                rank,
                                is_lazy: lazy,
                            });
                        }
                        let first = if newest_first { older + 1 } else { older };
                        let second = if newest_first { older } else { older + 1 };
                        for expected in [first, second] {
                            let (next, _) = pop_next(
                                &mut queue, None, &ctx, lazy, greedy, false, false, &mut 0, &mut 0,
                            );
                            assert_eq!(next.unwrap().id.get(), expected, "{name} lazy={lazy}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn lazy_queue_checks_its_deadline_before_evaluating_another_node() {
        let (domain, problem) = task();
        let params = Parameters {
            deadline: Some(Instant::now()),
            ..Parameters::default()
        };
        let ctx = SearchContext::new(&domain, &problem, &params);
        let plan = Plan::make_initial_plan(&ctx).unwrap();
        let mut queue = PlanQueue::new(false);
        queue.push(QueuedPlan {
            plan,
            rank: Rank::from_slice(&[0.0]),
            is_lazy: true,
        });
        let (next, _) = pop_next(
            &mut queue, None, &ctx, true, true, false, false, &mut 0, &mut 0,
        );
        assert!(next.is_none());
        assert_eq!(ctx.h_evals.get(), 0);
        assert_eq!(queue.len(), 1, "stopping must leave the node queued");
    }
}
