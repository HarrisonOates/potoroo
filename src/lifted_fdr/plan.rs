//! Lifted FDR partial plans and their refinement.
//!
//! A step is a schema whose variables are scoped by the step id in the
//! plan's [`LBindings`]. A causal link protects the consumer's condition `G(t̄)=y`
//! from its producer to its consumer. Step `w` with assignment `G(ū):=x`
//! threatens it when `w` may fall between them, `ū` may co-designate with `t̄`,
//! and `x` may differ from `y` (the SAS⁺ clobbering test, lifted as in FAPE).
//!
//! A threat is resolved by demotion, promotion, disjoint separation (for the
//! first position `i` that may differ: `u_j = t_j` for `j < i` and
//! `u_i ≠ t_i`), or agreement (equal instance and equal value, so the write is
//! not a change).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::bindings::{StepVarTypes, TypeContext};
use crate::chain::{self, Chain};
use crate::formula::Atom;
use crate::orderings::{BinaryOrderings, Ordering, StepTime};
use crate::predicates::Predicate;
use crate::terms::{Object, Term, Variable};
use crate::types::Type;

use super::binds::{ClassId, Constraint, LBindings, Resolved};
use super::objset::ObjSet;
use super::task::{LFact, LValue, LiftedTask};

pub use crate::plan::{GOAL_ID, INIT_ID};

/// No producer assignment: the link is supported by the initial state.
pub const FROM_INIT: u16 = u16::MAX;

/// Step ids are stored as `u16` (the goal as `u16::MAX`): plans hold many
/// links, open conditions and threats in persistent chains, and a threat
/// then fits a 48-byte chain node.
#[inline]
fn pack(step: usize) -> u16 {
    if step == GOAL_ID {
        u16::MAX
    } else {
        assert!(step < u16::MAX as usize, "at most 65534 plan steps");
        step as u16
    }
}

#[inline]
fn unpack(step: u16) -> usize {
    if step == u16::MAX {
        GOAL_ID
    } else {
        step as usize
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Link {
    producer: u16,
    consumer: u16,
    /// Condition index at the consumer (goal index for the goal step).
    pub cond: u16,
    /// Producer assignment index, or [`FROM_INIT`].
    pub assign: u16,
}

impl Link {
    pub fn new(producer: usize, consumer: usize, cond: u16, assign: u16) -> Link {
        Link {
            producer: pack(producer),
            consumer: pack(consumer),
            cond,
            assign,
        }
    }

    #[inline]
    pub fn producer(&self) -> usize {
        unpack(self.producer)
    }

    #[inline]
    pub fn consumer(&self) -> usize {
        unpack(self.consumer)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Open {
    consumer: u16,
    pub cond: u16,
}

impl Open {
    pub fn new(consumer: usize, cond: u16) -> Open {
        Open {
            consumer: pack(consumer),
            cond,
        }
    }

    #[inline]
    pub fn consumer(&self) -> usize {
        unpack(self.consumer)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Threat {
    step: u16,
    pub assign: u16,
    pub link: Link,
}

impl Threat {
    pub fn new(step: usize, assign: u16, link: Link) -> Threat {
        Threat {
            step: pack(step),
            assign,
            link,
        }
    }

    #[inline]
    pub fn step(&self) -> usize {
        unpack(self.step)
    }
}

/// Which child of a flaw's refinement: enough to rebuild exactly that child
/// from its parent, since children are generated deterministically. Queued
/// children can be kept as `(parent, flaw, choice)` and rebuilt when popped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Choice {
    NewStep {
        schema: u32,
        assign: u16,
        variant: u8,
    },
    Reuse {
        step: u32,
        assign: u16,
        variant: u8,
    },
    /// Initial-state support; `instance` indexes the `none` enumeration.
    Init {
        instance: u32,
        variant: u8,
    },
    /// The threat is no longer possible.
    Drop,
    Agree,
    Demote,
    Promote,
    Separate(u8),
    Bind(Object),
}

impl Choice {
    fn with_variant(self, v: u8) -> Choice {
        match self {
            Choice::NewStep { schema, assign, .. } => Choice::NewStep {
                schema,
                assign,
                variant: v,
            },
            Choice::Reuse { step, assign, .. } => Choice::Reuse {
                step,
                assign,
                variant: v,
            },
            Choice::Init { instance, .. } => Choice::Init {
                instance,
                variant: v,
            },
            other => other,
        }
    }

    fn variant(self) -> Option<u8> {
        match self {
            Choice::NewStep { variant, .. }
            | Choice::Reuse { variant, .. }
            | Choice::Init { variant, .. } => Some(variant),
            _ => None,
        }
    }

    /// Whether `self` names the candidate `key`, whatever its variant.
    fn names(self, key: Choice) -> bool {
        self.with_variant(0) == key.with_variant(0)
    }
}

/// Children with the choices that rebuild them.
pub type Children = Vec<(Choice, Plan)>;

#[derive(Debug, Clone)]
pub struct Plan {
    pub links: Option<Rc<Chain<Link>>>,
    /// Newest first.
    pub opens: super::seq::Seq<Open>,
    pub threats: Option<Rc<Chain<Threat>>>,
    /// Threats the threatening step's own condition already rules out
    /// ([`guard_excludes`], `POTOROO_LFDR_GUARD=1`): never flaws and never
    /// in the way of completion, but still propagated by [`force_threats`]
    /// (a forced ordering, or a dead end).
    pub lazy: Option<Rc<Chain<Threat>>>,
    pub orderings: Rc<BinaryOrderings>,
    pub bindings: LBindings,
    pub cost: usize,
    pub num_opens: usize,
    pub num_threats: usize,
}

/// A relation (static predicate or a variable's initial values) with a
/// membership set and per-position row indexes.
#[derive(Default)]
pub struct Table {
    pub rows: Vec<Vec<Object>>,
    set: crate::fasthash::FastSet<Vec<Object>>,
    by_position: crate::fasthash::FastMap<(usize, Object), Vec<u32>>,
}

impl Table {
    fn push(&mut self, row: Vec<Object>) {
        if !self.set.insert(row.clone()) {
            return;
        }
        let index = self.rows.len() as u32;
        for (i, o) in row.iter().enumerate() {
            self.by_position.entry((i, *o)).or_default().push(index);
        }
        self.rows.push(row);
    }

    fn contains(&self, row: &[Object]) -> bool {
        self.set.contains(row)
    }

    pub(super) fn with(&self, position: usize, object: Object) -> &[u32] {
        self.by_position
            .get(&(position, object))
            .map_or(&[], |v| v.as_slice())
    }
}

/// Types of global schema variables, for [`TypeContext`].
pub struct GlobalTypes(pub Vec<Type>);

impl StepVarTypes for GlobalTypes {
    fn var_type(&self, var: Variable, _: usize) -> Type {
        self.0[var.0 as usize]
    }
}

/// Static atoms by predicate, with per-position object indexes.
pub struct StaticIndex {
    tuples: HashMap<Predicate, Vec<Vec<Object>>>,
    members: HashSet<Atom>,
    by_position: HashMap<(Predicate, usize, Object), Vec<u32>>,
}

impl StaticIndex {
    pub fn new(atoms: &HashSet<Atom>) -> Self {
        let mut tuples: HashMap<Predicate, Vec<Vec<Object>>> = HashMap::new();
        let mut sorted: Vec<&Atom> = atoms.iter().collect();
        sorted.sort_by(|a, b| (a.predicate.0, &a.terms).cmp(&(b.predicate.0, &b.terms)));
        let mut by_position: HashMap<(Predicate, usize, Object), Vec<u32>> = HashMap::new();
        for atom in sorted {
            let rows = tuples.entry(atom.predicate).or_default();
            let row: Vec<Object> = atom.terms.iter().map(|t| t.as_object()).collect();
            for (i, o) in row.iter().enumerate() {
                by_position
                    .entry((atom.predicate, i, *o))
                    .or_default()
                    .push(rows.len() as u32);
            }
            rows.push(row);
        }
        StaticIndex {
            tuples,
            members: atoms.clone(),
            by_position,
        }
    }

    /// Whether some static atom matches `atom` with bound terms `bound`.
    fn possible(&self, atom: &Atom, bound: &[Term]) -> bool {
        let Some(rows) = self.tuples.get(&atom.predicate) else {
            return false;
        };
        if bound.iter().all(|t| t.object()) {
            return self.members.contains(&Atom {
                predicate: atom.predicate,
                terms: bound.to_vec(),
            });
        }
        let mut best: Option<&Vec<u32>> = None;
        for (i, t) in bound.iter().enumerate() {
            if let Term::Object(o) = t {
                match self.by_position.get(&(atom.predicate, i, *o)) {
                    None => return false,
                    Some(list) if best.is_none_or(|b| list.len() < b.len()) => best = Some(list),
                    _ => {}
                }
            }
        }
        let matches = |row: &Vec<Object>| {
            bound
                .iter()
                .zip(row)
                .all(|(t, o)| !matches!(t, Term::Object(b) if b != o))
        };
        match best {
            Some(list) => list.iter().any(|&r| matches(&rows[r as usize])),
            None => !rows.is_empty(),
        }
    }

    pub fn contains(&self, atom: &Atom) -> bool {
        self.members.contains(atom)
    }

    /// Rows of a static predicate.
    pub fn rows(&self, predicate: Predicate) -> &[Vec<Object>] {
        self.tuples
            .get(&predicate)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }
}

/// A term of a new step's assignment: an object, or a global variable
/// ranging over its type.
#[derive(Clone, Copy)]
enum NewSide {
    Object(Object),
    Var(u32),
}

/// A schema assignment as a new step would add it.
struct NewWriter {
    inv: Vec<NewSide>,
    args: Vec<NewSide>,
}

/// A term of an existing step resolved in a plan's bindings: an object, or
/// its class's domain.
#[derive(Clone, Copy)]
enum PlanSide<'b> {
    Object(Object),
    Domain(&'b ObjSet),
}

/// What refinement needs from the task.
pub struct Ctx<'a> {
    pub task: &'a LiftedTask,
    pub types: TypeContext<'a>,
    pub statics: StaticIndex,
    /// Assignments by variable: (schema, assignment index).
    pub writers: HashMap<u32, Vec<(u32, u16)>>,
    /// Initial values by variable.
    pub init_by_var: HashMap<u32, Vec<(Vec<Object>, LValue)>>,
    /// Initial facts per (variable, part) as rows `inv ++ counted args`.
    pub init_rows: crate::fasthash::FastMap<(u32, u16), Table>,
    /// Static relations by predicate.
    pub static_tables: crate::fasthash::FastMap<Predicate, Table>,
    /// Instances with an initial value (the keys of the task's `init`), by
    /// variable.
    init_instances: crate::fasthash::FastMap<u32, crate::fasthash::FastSet<Vec<Object>>>,
    /// Number of objects (ids are contiguous from 0).
    pub num_objects: usize,
    /// Objects of each global variable's type, as bitsets.
    var_sets: Vec<ObjSet>,
    /// Assignments as a new step would add them, by variable (index) and
    /// then value part (`None` for `none`), for counting new-step
    /// refinements without unifiers.
    new_writers: Vec<Vec<(Option<u16>, Vec<NewWriter>)>>,
    /// Interchangeable objects (Fox & Long), for breaking value symmetry in
    /// binding flaws; `None` disables it.
    pub symmetries: Option<Rc<crate::symmetry::ObjectSymmetries>>,
    /// Positive threats (SNLP, McAllester & Rosenblitt 1991): a link's
    /// producer must be the last writer of its instance before the consumer,
    /// so a step that may write the instance in between threatens the link
    /// whatever value it writes, and agreement is no resolution. Sibling
    /// plans then have disjoint completions. `POTOROO_LFDR_POSITIVE=1`.
    pub positive: bool,
    /// Per schema, the conditions `(index, variable, part)` it consumes
    /// once and for all: it requires `v(x) = a` and overwrites `v(x)`, and no
    /// schema writes part `a` of `v`. Only the initial state supplies such a
    /// value, once per instance, so two steps can never consume the same
    /// instance: a new step gets `x != x'` against every such step already in
    /// the plan, instead of separable threats found and resolved later.
    /// Single-term instances only; see [`consumed_once`] for which parts
    /// qualify.
    pub consumed_once: Vec<Vec<(u16, u32, u16)>>,
    /// Per schema and assignment, the condition the schema requires of the
    /// same instance (same variable, same terms), if any. A step that needs
    /// `v(x) = h` at its start cannot run while a link holds `v(x)` at a
    /// value `h` cannot equal, so it does not threaten that link
    /// ([`guard_excludes`]). Off unless `POTOROO_LFDR_GUARD=1`: the threats it
    /// drops often carry forced orderings that prune the search.
    pub guards: Vec<Vec<Option<u16>>>,
}

/// [`Ctx::consumed_once`]. A value part `a` of variable `v` holds at most
/// once per instance when every assignment that writes it consumes, on the
/// same instance of `v`, a part that itself holds at most once (parts no
/// schema writes are the base case). Writers then only move an instance
/// along an acyclic chain of such parts, entered only initially, so each
/// part is visited at most once (childsnack: a sandwich goes `notexist`,
/// `at_kitchen`, `ontray` once each). `POTOROO_LFDR_CONSUMED=base` keeps
/// only the base case; `=0` disables the rule.
fn consumed_once(task: &LiftedTask) -> Vec<Vec<(u16, u32, u16)>> {
    let mode = std::env::var("POTOROO_LFDR_CONSUMED").unwrap_or_default();
    if mode == "0" {
        return vec![Vec::new(); task.schemas.len()];
    }
    let part = |v: &LValue| match v {
        LValue::None => u16::MAX,
        LValue::Part { part, .. } => *part,
    };
    // Each write, with the parts its schema requires of the same instance.
    let mut writes: Vec<((u32, u16), Vec<u16>)> = Vec::new();
    for schema in &task.schemas {
        for a in &schema.assigns {
            let required = schema
                .conditions
                .iter()
                .filter(|c| c.var == a.fact.var && c.inv == a.fact.inv && c.value != a.fact.value)
                .map(|c| part(&c.value))
                .collect();
            writes.push(((a.fact.var, part(&a.fact.value)), required));
        }
    }
    let written: HashSet<(u32, u16)> = writes.iter().map(|(k, _)| *k).collect();
    let mut once: HashSet<(u32, u16)> = HashSet::new();
    let candidates: HashSet<(u32, u16)> = task
        .schemas
        .iter()
        .flat_map(|s| s.conditions.iter().map(|c| (c.var, part(&c.value))))
        .collect();
    for k in &candidates {
        if !written.contains(k) {
            once.insert(*k);
        }
    }
    if mode != "base" {
        loop {
            let mut grew = false;
            for k in &candidates {
                if once.contains(k) {
                    continue;
                }
                let ok = writes
                    .iter()
                    .filter(|(w, _)| w == k)
                    .all(|(_, req)| req.iter().any(|q| once.contains(&(k.0, *q))));
                if ok {
                    once.insert(*k);
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
    }
    task.schemas
        .iter()
        .map(|schema| {
            schema
                .conditions
                .iter()
                .enumerate()
                .filter(|(_, c)| {
                    c.inv.len() == 1
                        && once.contains(&(c.var, part(&c.value)))
                        && schema.assigns.iter().any(|a| {
                            a.fact.var == c.var && a.fact.inv == c.inv && a.fact.value != c.value
                        })
                })
                .map(|(i, c)| (i as u16, c.var, part(&c.value)))
                .collect()
        })
        .collect()
}

impl<'a> Ctx<'a> {
    pub fn new(task: &'a LiftedTask, types: TypeContext<'a>) -> Self {
        let mut writers: HashMap<u32, Vec<(u32, u16)>> = HashMap::new();
        for (s, schema) in task.schemas.iter().enumerate() {
            for (a, assign) in schema.assigns.iter().enumerate() {
                writers
                    .entry(assign.fact.var)
                    .or_default()
                    .push((s as u32, a as u16));
            }
        }
        let mut init_by_var: HashMap<u32, Vec<(Vec<Object>, LValue)>> = HashMap::new();
        let mut init: Vec<_> = task.init.iter().collect();
        init.sort();
        for ((var, inv), value) in init {
            init_by_var
                .entry(*var)
                .or_default()
                .push((inv.clone(), value.clone()));
        }
        let mut init_rows: crate::fasthash::FastMap<(u32, u16), Table> = Default::default();
        for (var, entries) in &init_by_var {
            for (inv, value) in entries {
                if let LValue::Part { part, args } = value {
                    let mut row = inv.clone();
                    row.extend(args.iter().map(|t| t.as_object()));
                    init_rows.entry((*var, *part)).or_default().push(row);
                }
            }
        }
        let mut static_tables: crate::fasthash::FastMap<Predicate, Table> = Default::default();
        let mut statics: Vec<&Atom> = task.static_atoms.iter().collect();
        statics.sort_by(|a, b| (a.predicate.0, &a.terms).cmp(&(b.predicate.0, &b.terms)));
        for atom in statics {
            static_tables
                .entry(atom.predicate)
                .or_default()
                .push(atom.terms.iter().map(|t| t.as_object()).collect());
        }
        let mut by_type: HashMap<Type, ObjSet> = HashMap::new();
        let var_sets: Vec<ObjSet> = task
            .var_types
            .iter()
            .map(|ty| {
                by_type
                    .entry(*ty)
                    .or_insert_with(|| types.compatible_objects(*ty).into_iter().collect())
                    .clone()
            })
            .collect();
        let side = |t: &Term| match t {
            Term::Object(o) => NewSide::Object(*o),
            Term::Variable(v) => NewSide::Var(v.0),
        };
        let num_vars = writers.keys().map(|v| *v as usize + 1).max().unwrap_or(0);
        let mut new_writers: Vec<Vec<(Option<u16>, Vec<NewWriter>)>> =
            (0..num_vars).map(|_| Vec::new()).collect();
        for (var, list) in &writers {
            let by_part = &mut new_writers[*var as usize];
            for &(s, a) in list {
                let fact = &task.schemas[s as usize].assigns[a as usize].fact;
                let (part, args) = match &fact.value {
                    LValue::None => (None, Vec::new()),
                    LValue::Part { part, args } => (Some(*part), args.iter().map(side).collect()),
                };
                let writer = NewWriter {
                    inv: fact.inv.iter().map(side).collect(),
                    args,
                };
                match by_part.iter_mut().find(|(p, _)| *p == part) {
                    Some((_, ws)) => ws.push(writer),
                    None => by_part.push((part, vec![writer])),
                }
            }
        }
        let mut init_instances: crate::fasthash::FastMap<
            u32,
            crate::fasthash::FastSet<Vec<Object>>,
        > = Default::default();
        for (var, inv) in task.init.keys() {
            init_instances.entry(*var).or_default().insert(inv.clone());
        }
        let consumed_once = consumed_once(task);
        let guard_off = !std::env::var("POTOROO_LFDR_GUARD").is_ok_and(|v| v == "1");
        let guards = task
            .schemas
            .iter()
            .map(|schema| {
                schema
                    .assigns
                    .iter()
                    .map(|a| {
                        if guard_off {
                            return None;
                        }
                        schema
                            .conditions
                            .iter()
                            .position(|c| c.var == a.fact.var && c.inv == a.fact.inv)
                            .map(|i| i as u16)
                    })
                    .collect()
            })
            .collect();
        Ctx {
            task,
            types,
            consumed_once,
            guards,
            init_instances,
            init_rows,
            static_tables,
            var_sets,
            new_writers,
            num_objects: types.constants.owned_objects().count()
                + types.objects.owned_objects().count(),
            symmetries: None,
            positive: std::env::var("POTOROO_LFDR_POSITIVE").is_ok_and(|v| v == "1"),
            statics: StaticIndex::new(&task.static_atoms),
            writers,
            init_by_var,
        }
    }

    /// The objects of a global variable's type.
    pub fn type_set(&self, var: Variable) -> ObjSet {
        self.var_sets[var.0 as usize].clone()
    }

    /// Adds a step of `schema` (index `schema_index`) to the plan's bindings.
    fn add_step_bindings(
        &self,
        bindings: &mut LBindings,
        schema_index: u32,
        schema: &super::task::LSchema,
    ) {
        bindings.add_step(
            schema_index,
            schema.var_base,
            (0..schema.var_count).map(|i| self.type_set(Variable(schema.var_base + i))),
        );
    }

    pub fn schema_of(&self, plan: &Plan, step: usize) -> &super::task::LSchema {
        &self.task.schemas[plan.bindings.steps()[step - 1] as usize]
    }

    /// The condition a link or open condition protects.
    pub fn condition(&self, plan: &Plan, consumer: usize, cond: u16) -> &LFact {
        if consumer == GOAL_ID {
            &self.task.goal[cond as usize]
        } else {
            &self.schema_of(plan, consumer).conditions[cond as usize]
        }
    }

    pub fn assignment(&self, plan: &Plan, step: usize, assign: u16) -> &LFact {
        &self.schema_of(plan, step).assigns[assign as usize].fact
    }
}

/// Adds scoped (in)equalities, or `None` if inconsistent.
fn constrain(_ctx: &Ctx, bindings: &LBindings, constraints: &[Constraint]) -> Option<LBindings> {
    bindings.add(constraints)
}

/// Whether `constraints` are consistent with `bindings`: as
/// `constrain(..).is_some()`, but settled without copying the bindings when
/// one constraint is already impossible (more constraints only narrow, merge
/// and separate classes, so it stays impossible) or every one already holds.
///
/// It is also settled when exactly one constraint does not already hold and
/// it is an equality, possible on its own, over classes with no
/// distinctness: merging such classes, or binding such a class to an object
/// of its domain, cannot fail.
fn consistent(bindings: &LBindings, constraints: &[Constraint]) -> bool {
    let mut pending = 0usize;
    let mut free = true;
    let undistinguished = |r: Resolved| match r {
        Resolved::Object(_) => true,
        Resolved::Class(k) => bindings.distinct(k).is_empty(),
    };
    for &(l, ls, r, rs, equal) in constraints {
        if equal {
            if !bindings.terms_can_equal(l, ls, r, rs) {
                return false;
            }
            if !bindings.terms_equal(l, ls, r, rs) {
                pending += 1;
                free = free
                    && undistinguished(bindings.resolve(l, ls))
                    && undistinguished(bindings.resolve(r, rs));
            }
        } else {
            match (bindings.resolve(l, ls), bindings.resolve(r, rs)) {
                (Resolved::Object(a), Resolved::Object(b)) if a == b => return false,
                (Resolved::Class(a), Resolved::Class(b)) if a == b => return false,
                (Resolved::Object(_), Resolved::Object(_)) => {}
                _ => {
                    pending += 1;
                    free = false;
                }
            }
        }
    }
    pending == 0 || (pending == 1 && free) || bindings.add(constraints).is_some()
}

/// Equalities unifying two facts' instances and values, or `None` when their
/// variables or value kinds differ.
fn unifier(f: &LFact, fs: usize, g: &LFact, gs: usize, out: &mut Vec<Constraint>) -> bool {
    if f.var != g.var {
        return false;
    }
    for (a, b) in f.inv.iter().zip(&g.inv) {
        out.push((*a, fs, *b, gs, true));
    }
    match (&f.value, &g.value) {
        (LValue::None, LValue::None) => true,
        (LValue::Part { part: p, args: a }, LValue::Part { part: q, args: b }) if p == q => {
            for (x, y) in a.iter().zip(b) {
                out.push((*x, fs, *y, gs, true));
            }
            true
        }
        _ => false,
    }
}

impl Plan {
    pub fn initial(ctx: &Ctx) -> Option<Plan> {
        let mut opens = super::seq::Seq::default();
        let goals: Vec<Open> = (0..ctx.task.goal.len())
            .map(|i| Open::new(GOAL_ID, i as u16))
            .collect();
        opens.prepend(&goals);
        let mut bindings = LBindings::default();
        let goal_constraints: Vec<Constraint> = ctx
            .task
            .goal_equalities
            .iter()
            .map(|(l, r)| (*l, GOAL_ID, *r, GOAL_ID, true))
            .chain(
                ctx.task
                    .goal_inequalities
                    .iter()
                    .map(|(l, r)| (*l, GOAL_ID, *r, GOAL_ID, false)),
            )
            .collect();
        bindings = constrain(ctx, &bindings, &goal_constraints)?;
        Some(Plan {
            links: None,
            num_opens: ctx.task.goal.len(),
            opens,
            threats: None,
            lazy: None,
            orderings: Rc::new(BinaryOrderings::new()),
            bindings,
            cost: 0,
            num_threats: 0,
        })
    }

    /// Counts the plan's allocations beyond the struct itself
    /// ([`super::memstat`]).
    pub fn walk(&self, m: &mut super::memstat::Mem) {
        fn chain<T>(m: &mut super::memstat::Mem, kind: &'static str, mut c: &Option<Rc<Chain<T>>>) {
            while let Some(n) = c {
                if !m.rc(kind, n) {
                    break;
                }
                c = &n.tail;
            }
        }
        chain(m, "plan.links", &self.links);
        self.opens.walk(m, "plan.opens");
        chain(m, "plan.threats", &self.threats);
        if m.rc("orderings", &self.orderings) {
            self.orderings.walk(m);
        }
        self.bindings.walk(m);
    }

    pub fn num_steps(&self) -> usize {
        self.bindings.steps().len()
    }

    pub fn complete(&self) -> bool {
        self.num_opens == 0 && self.num_threats == 0
    }

    fn without_open(&self, open: Open) -> Plan {
        let mut plan = self.clone();
        plan.opens = self.opens.remove(&open);
        plan.num_opens -= 1;
        plan
    }

    fn without_threat(&self, threat: Threat) -> Plan {
        let mut plan = self.clone();
        plan.threats = chain::remove(&self.threats, &threat);
        plan.num_threats -= 1;
        plan
    }

    fn add_threat(&mut self, threat: Threat) {
        self.threats = chain::cons(threat, self.threats.take());
        self.num_threats += 1;
    }

    /// Adds a threat of [`threat_kind`] `kind`.
    fn add_threat_kind(&mut self, kind: Option<bool>, threat: Threat) {
        match kind {
            None => {}
            Some(false) => self.add_threat(threat),
            Some(true) => self.lazy = chain::cons(threat, self.lazy.take()),
        }
    }
}

fn before(a: usize, b: usize) -> Ordering {
    Ordering::new(a, StepTime::AtEnd, b, StepTime::AtStart)
}

/// Whether step `w`'s assignment may clobber `link` under the current
/// orderings and bindings.
/// Whether step `w`'s condition on the instance its assignment `assign`
/// writes ([`Ctx::guards`]) rules out `w` running while `f` (a condition of
/// step `c`, protected by a link) holds: the two values cannot be equal.
///
/// Sound in place of the threat: in a linearisation of a complete plan,
/// take the earliest step `s` whose condition fails, with link `q -> s`,
/// and the first step `z` after `q` writing the instance before `s`.
/// Were `z`'s threat on the link kept, it would be ordered out of the
/// interval; so it was excluded here, yet at `z`'s start the instance
/// still holds `q`'s value, which `z`'s condition cannot equal: `z` fails
/// first. Not used for positive threats.
fn guard_excludes(
    ctx: &Ctx,
    plan: &Plan,
    b: &LBindings,
    w: usize,
    assign: u16,
    f: &LFact,
    c: usize,
) -> bool {
    if ctx.positive {
        return false;
    }
    let schema = ctx.schema_of(plan, w);
    let Some(i) = ctx.guards[plan.bindings.steps()[w - 1] as usize][assign as usize] else {
        return false;
    };
    let h = &schema.conditions[i as usize];
    match (&h.value, &f.value) {
        (LValue::None, LValue::None) => false,
        (LValue::Part { part: p, args: a }, LValue::Part { part: q, args: x }) if p == q => !a
            .iter()
            .zip(x)
            .all(|(y, v)| b.terms_can_equal(*y, w, *v, c)),
        _ => true,
    }
}

pub fn threatens(ctx: &Ctx, plan: &Plan, w: usize, assign: u16, link: &Link) -> bool {
    threat_kind(ctx, plan, w, assign, link) == Some(false)
}

/// `None` when `w` does not threaten `link`, else whether the threat is
/// lazy ([`Plan::lazy`]).
fn threat_kind(ctx: &Ctx, plan: &Plan, w: usize, assign: u16, link: &Link) -> Option<bool> {
    if !threatens_raw(ctx, plan, w, assign, link) {
        return None;
    }
    let f = ctx.condition(plan, link.consumer(), link.cond);
    Some(guard_excludes(
        ctx,
        plan,
        &plan.bindings,
        w,
        assign,
        f,
        link.consumer(),
    ))
}

/// [`threatens`] without the guard.
fn threatens_raw(ctx: &Ctx, plan: &Plan, w: usize, assign: u16, link: &Link) -> bool {
    if w == link.producer() || w == link.consumer() {
        return false;
    }
    let f = ctx.condition(plan, link.consumer(), link.cond);
    let g = ctx.assignment(plan, w, assign);
    if f.var != g.var {
        return false;
    }
    if !(plan
        .orderings
        .possibly_after(w, StepTime::AtEnd, link.producer(), StepTime::AtEnd)
        && plan
            .orderings
            .possibly_before(w, StepTime::AtEnd, link.consumer(), StepTime::AtStart))
    {
        return false;
    }
    let b = &plan.bindings;
    let c = link.consumer();
    if !f
        .inv
        .iter()
        .zip(&g.inv)
        .all(|(t, u)| b.terms_can_equal(*u, w, *t, c))
    {
        return false;
    }
    if ctx.positive {
        return true;
    }
    match (&f.value, &g.value) {
        (LValue::None, LValue::None) => false,
        (LValue::Part { part: p, args: a }, LValue::Part { part: q, args: x }) if p == q => {
            !a.iter().zip(x).all(|(y, v)| b.terms_equal(*v, w, *y, c))
        }
        _ => true,
    }
}

/// Threats between a new link and every step.
fn link_threats(ctx: &Ctx, plan: &mut Plan, link: Link) {
    let var = ctx.condition(plan, link.consumer(), link.cond).var;
    for w in 1..=plan.num_steps() {
        let schema = ctx.schema_of(plan, w);
        for (a, assign) in schema.assigns.iter().enumerate() {
            if assign.fact.var == var {
                plan.add_threat_kind(
                    threat_kind(ctx, plan, w, a as u16, &link),
                    Threat::new(w, a as u16, link),
                );
            }
        }
    }
}

/// Threats from a new step against every existing link.
fn step_threats(ctx: &Ctx, plan: &mut Plan, w: usize) {
    let links: Vec<Link> = chain::iter(&plan.links).copied().collect();
    let n = ctx.schema_of(plan, w).assigns.len();
    for link in links {
        for a in 0..n as u16 {
            plan.add_threat_kind(threat_kind(ctx, plan, w, a, &link), Threat::new(w, a, link));
        }
    }
}

/// Static and in-step constraints of `step` hold under the bindings, as far
/// as they are decided.
pub fn step_statics_possible(ctx: &Ctx, plan: &Plan, step: usize) -> bool {
    let schema = ctx.schema_of(plan, step);
    let resolve = |a: &Atom| -> Vec<Term> {
        a.terms
            .iter()
            .map(|t| plan.bindings.binding(*t, step))
            .collect()
    };
    schema
        .statics
        .iter()
        .all(|a| ctx.statics.possible(a, &resolve(a)))
        && schema.negated_statics.iter().all(|a| {
            let terms = resolve(a);
            !(terms.iter().all(|t| t.object())
                && ctx.statics.contains(&Atom {
                    predicate: a.predicate,
                    terms,
                }))
        })
}

pub fn all_statics_possible(ctx: &Ctx, plan: &Plan) -> bool {
    (1..=plan.num_steps()).all(|s| step_statics_possible(ctx, plan, s))
}

/// Adds the link `producer → consumer` (bindings already unified), then the
/// constraints that keep a `none` write from being overridden by an add of
/// the same step, and the new threats. Several children when that constraint
/// is a disjunction; each is tagged with `key` and its variant index, and
/// `only` keeps just the variant it names.
fn finish_link(
    ctx: &Ctx,
    mut plan: Plan,
    link: Link,
    key: Choice,
    only: Option<Choice>,
    out: &mut Children,
) {
    plan.links = chain::cons(link, plan.links.take());
    let mut variants = vec![plan];
    if link.producer() != INIT_ID && link.producer() != GOAL_ID {
        let fact = ctx
            .assignment(&variants[0], link.producer(), link.assign)
            .clone();
        if fact.value == LValue::None {
            let schema = ctx.schema_of(&variants[0], link.producer());
            for add in schema
                .assigns
                .iter()
                .filter(|a| a.fact.var == fact.var && a.fact.value != LValue::None)
            {
                // The add wins when its instance co-designates: require a
                // differing position (disjoint branches).
                let mut next = Vec::new();
                for plan in variants {
                    for i in 0..fact.inv.len() {
                        let mut cs: Vec<Constraint> = (0..i)
                            .map(|j| {
                                (
                                    fact.inv[j],
                                    link.producer(),
                                    add.fact.inv[j],
                                    link.producer(),
                                    true,
                                )
                            })
                            .collect();
                        cs.push((
                            fact.inv[i],
                            link.producer(),
                            add.fact.inv[i],
                            link.producer(),
                            false,
                        ));
                        if let Some(b) = constrain(ctx, &plan.bindings, &cs) {
                            let mut p = plan.clone();
                            p.bindings = b;
                            next.push(p);
                        }
                    }
                }
                variants = next;
            }
        }
    }
    for (v, mut plan) in variants.into_iter().enumerate() {
        let choice = key.with_variant(v as u8);
        if only.is_some_and(|o| o.variant() != choice.variant()) {
            continue;
        }
        // A new initial-state link is a new table constraint: check it now
        // when ground, else have propagation revisit its classes.
        if link.producer() == INIT_ID {
            let f = ctx.condition(&plan, link.consumer(), link.cond);
            if let LValue::Part { part, args } = &f.value {
                let terms: Vec<Resolved> = f
                    .inv
                    .iter()
                    .chain(args)
                    .map(|t| plan.bindings.resolve(*t, link.consumer()))
                    .collect();
                if terms.iter().all(|t| matches!(t, Resolved::Object(_))) {
                    let row: Vec<Object> = terms
                        .iter()
                        .map(|t| match t {
                            Resolved::Object(o) => *o,
                            Resolved::Class(_) => unreachable!(),
                        })
                        .collect();
                    if !ctx.init_rows[&(f.var, *part)].contains(&row) {
                        continue;
                    }
                }
                for t in terms {
                    if let Resolved::Class(k) = t {
                        plan.bindings.touch(k);
                    }
                }
            }
        }
        let Some(bindings) = propagate_statics(ctx, &plan) else {
            continue;
        };
        plan.bindings = bindings;
        link_threats(ctx, &mut plan, link);
        out.push((choice, plan));
    }
}

/// Children resolving an open condition: new steps, reused steps, init.
/// With `only`, just the child that choice names (for rebuilding a queued
/// child).
pub fn refine_open(ctx: &Ctx, plan: &Plan, open: Open, only: Option<Choice>) -> Children {
    refine_open_with(ctx, plan, open, only, true)
}

/// As [`refine_open`]; without `new_steps`, only links from existing steps
/// and the initial state (for the zero-step check).
pub fn refine_open_with(
    ctx: &Ctx,
    plan: &Plan,
    open: Open,
    only: Option<Choice>,
    new_steps: bool,
) -> Children {
    let base = plan.without_open(open);
    let fact = ctx.condition(plan, open.consumer(), open.cond).clone();
    let c = open.consumer();
    let mut out = Vec::new();
    let mut cs = Vec::new();
    // New steps.
    let writers = if new_steps {
        ctx.writers
            .get(&fact.var)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    } else {
        &[]
    };
    for &(schema_index, a) in writers {
        let key = Choice::NewStep {
            schema: schema_index,
            assign: a,
            variant: 0,
        };
        if only.is_some_and(|o| !o.names(key)) {
            continue;
        }
        let schema = &ctx.task.schemas[schema_index as usize];
        // Static atoms without variables are decided now.
        if schema
            .statics
            .iter()
            .any(|a| a.terms.iter().all(|t| t.object()) && !ctx.statics.contains(a))
        {
            continue;
        }
        let n = base.num_steps() + 1;
        cs.clear();
        if !unifier(&schema.assigns[a as usize].fact, n, &fact, c, &mut cs) {
            continue;
        }
        for (l, r) in &schema.equalities {
            cs.push((*l, n, *r, n, true));
        }
        for (l, r) in &schema.inequalities {
            cs.push((*l, n, *r, n, false));
        }
        // Instances consumed once ([`Ctx::consumed_once`]) differ from those
        // the plan's other steps consume.
        for &(ci, var, part) in &ctx.consumed_once[schema_index as usize] {
            let t = schema.conditions[ci as usize].inv[0];
            for m in 1..n {
                let other = base.bindings.steps()[m - 1] as usize;
                for &(cj, var2, part2) in &ctx.consumed_once[other] {
                    if var2 == var && part2 == part {
                        let u = ctx.task.schemas[other].conditions[cj as usize].inv[0];
                        cs.push((t, n, u, m, false));
                    }
                }
            }
        }
        let Some(orderings) = base.orderings.refine_with_step(before(n, c), n) else {
            continue;
        };
        let mut with_step = base.bindings.clone();
        ctx.add_step_bindings(&mut with_step, schema_index, schema);
        let Some(bindings) = constrain(ctx, &with_step, &cs) else {
            continue;
        };
        let mut child = base.clone();
        child.orderings = orderings;
        child.bindings = bindings;
        child.cost += schema.cost;
        let new: Vec<Open> = (0..schema.conditions.len())
            .map(|k| Open::new(n, k as u16))
            .collect();
        child.opens.prepend(&new);
        child.num_opens += new.len();
        step_threats(ctx, &mut child, n);
        finish_link(
            ctx,
            child,
            Link::new(n, c, open.cond, a),
            key,
            only,
            &mut out,
        );
    }
    // Reuse.
    for w in 1..=base.num_steps() {
        if w == c
            || !base
                .orderings
                .possibly_before(w, StepTime::AtEnd, c, StepTime::AtStart)
        {
            continue;
        }
        let schema = ctx.schema_of(&base, w);
        for (a, assign) in schema.assigns.iter().enumerate() {
            let key = Choice::Reuse {
                step: w as u32,
                assign: a as u16,
                variant: 0,
            };
            if only.is_some_and(|o| !o.names(key)) {
                continue;
            }
            cs.clear();
            if !unifier(&assign.fact, w, &fact, c, &mut cs) {
                continue;
            }
            let Some(orderings) = base.orderings.refine(before(w, c)) else {
                continue;
            };
            let Some(bindings) = constrain(ctx, &base.bindings, &cs) else {
                continue;
            };
            let mut child = base.clone();
            child.orderings = orderings;
            child.bindings = bindings;
            // A new ordering can retire no threat but may create none either:
            // existing threats are re-checked on selection.
            finish_link(
                ctx,
                child,
                Link::new(w, c, open.cond, a as u16),
                key,
                only,
                &mut out,
            );
        }
    }
    // Initial state.
    let link = Link::new(INIT_ID, c, open.cond, FROM_INIT);
    match &fact.value {
        LValue::Part { part, .. } => {
            // One child: the condition's tuple must be an initial fact, a
            // table constraint that `propagate_statics` narrows, rather than
            // one child per matching fact.
            let key = Choice::Init {
                instance: 0,
                variant: 0,
            };
            if ctx.init_rows.contains_key(&(fact.var, *part)) && only.is_none_or(|o| o.names(key)) {
                finish_link(ctx, base.clone(), link, key, only, &mut out);
            }
        }
        LValue::None => {
            // Instances with no initial member, consistent with the bindings.
            let domains: Vec<Vec<Object>> = fact
                .inv
                .iter()
                .map(|t| match base.bindings.resolve(*t, c) {
                    Resolved::Object(o) => vec![o],
                    Resolved::Class(k) => base.bindings.domain(k).iter().collect(),
                })
                .collect();
            let mut tuple = Vec::with_capacity(domains.len());
            fn product(
                i: usize,
                domains: &[Vec<Object>],
                tuple: &mut Vec<Object>,
                visit: &mut dyn FnMut(&[Object]),
            ) {
                if i == domains.len() {
                    visit(tuple);
                    return;
                }
                for &o in &domains[i] {
                    tuple.push(o);
                    product(i + 1, domains, tuple, visit);
                    tuple.pop();
                }
            }
            let mut index = 0u32;
            product(0, &domains, &mut tuple, &mut |inv: &[Object]| {
                let key = Choice::Init {
                    instance: index,
                    variant: 0,
                };
                index += 1;
                if only.is_some_and(|o| !o.names(key))
                    || ctx.task.init.contains_key(&(fact.var, inv.to_vec()))
                {
                    return;
                }
                let cs: Vec<Constraint> = fact
                    .inv
                    .iter()
                    .zip(inv)
                    .map(|(t, o)| (*t, c, Term::Object(*o), INIT_ID, true))
                    .collect();
                if let Some(bindings) = constrain(ctx, &base.bindings, &cs) {
                    let mut child = base.clone();
                    child.bindings = bindings;
                    finish_link(ctx, child, link, key, only, &mut out);
                }
            });
        }
    }
    out
}

/// Extends `witness` (an object per class id, from an ancestor) to a solution
/// of the plan's binding constraints, or `None`. Classes whose inherited
/// value is missing or no longer allowed are searched depth-first, smallest
/// domain first, within `budget` assignments; every static atom, negated
/// static and initial-state link is checked as a table lookup once its
/// classes have values. The bindings are not changed.
pub fn extend_witness(ctx: &Ctx, plan: &Plan, witness: &Witness, budget: usize) -> Option<Witness> {
    let b = &plan.bindings;
    // Bound classes need no entry: their constant is read first.
    let mut w = witness.clone();
    // Classes to search: unbound with no valid inherited value.
    let unbound: Vec<ClassId> = b.unbound_classes().collect();
    let mut missing: Vec<ClassId> = Vec::new();
    for &c in &unbound {
        let ok = w.get(c).is_some_and(|o| b.domain(c).contains(o));
        if !ok {
            w.set(c, None);
            missing.push(c);
        }
    }
    // Distinct pairs between inherited values that now collide.
    for &c in &unbound {
        if let Some(o) = w.get(c) {
            if b.distinct(c)
                .iter()
                .any(|&d| d != c && rep_value(b, &w, d) == Some(o))
                && !missing.contains(&c)
            {
                w.set(c, None);
                missing.push(c);
            }
        }
    }
    // Constraints: a step's static atom (negated or not) or an initial-state
    // link, as borrowed terms resolved on demand.
    struct Spec<'t> {
        inv: &'t [Term],
        args: &'t [Term],
        step: usize,
        table: Option<&'t Table>,
        positive: bool,
    }
    let mut specs: Vec<Spec> = Vec::new();
    for step in 1..=plan.num_steps() {
        let schema = ctx.schema_of(plan, step);
        for (atoms, positive) in [(&schema.statics, true), (&schema.negated_statics, false)] {
            for atom in atoms {
                specs.push(Spec {
                    inv: &atom.terms,
                    args: &[],
                    step,
                    table: ctx.static_tables.get(&atom.predicate),
                    positive,
                });
            }
        }
    }
    for link in chain::iter(&plan.links) {
        if link.producer() != INIT_ID {
            continue;
        }
        let f = ctx.condition(plan, link.consumer(), link.cond);
        if let LValue::Part { part, args } = &f.value {
            specs.push(Spec {
                inv: &f.inv,
                args,
                step: link.consumer(),
                table: ctx.init_rows.get(&(f.var, *part)),
                positive: true,
            });
        }
    }
    let mut row: Vec<Object> = Vec::new();
    let mut holds = |spec: &Spec, w: &Witness| -> Option<bool> {
        row.clear();
        for t in spec.inv.iter().chain(spec.args) {
            row.push(match b.resolve(*t, spec.step) {
                Resolved::Object(o) => o,
                Resolved::Class(k) => rep_value(b, w, k)?,
            });
        }
        let member = spec.table.is_some_and(|t| t.contains(&row));
        Some(member == spec.positive)
    };
    // Constraints over inherited values only: a failure means some class in
    // them must be searched again. Rather than diagnose, give up.
    let mut pending: Vec<usize> = Vec::new();
    for (i, spec) in specs.iter().enumerate() {
        match holds(spec, &w) {
            Some(true) => {}
            Some(false) => return None,
            None => pending.push(i),
        }
    }
    if missing.is_empty() {
        return Some(w);
    }
    missing.sort_by_key(|&c| (b.domain(c).len(), c));
    // The pending constraints each mention, by the last missing class
    // (in search order) they contain: checked once that class has a value.
    let position = |c: ClassId| missing.iter().position(|&m| m == c);
    let mut at: Vec<Vec<usize>> = vec![Vec::new(); missing.len()];
    for i in pending {
        let spec = &specs[i];
        let last = spec
            .inv
            .iter()
            .chain(spec.args)
            .filter_map(|t| match b.resolve(*t, spec.step) {
                Resolved::Class(k) => position(rep_class(b, k)),
                Resolved::Object(_) => None,
            })
            .max()?;
        at[last].push(i);
    }
    let mut budget = budget;
    fn search(
        i: usize,
        missing: &[ClassId],
        at: &[Vec<usize>],
        b: &LBindings,
        w: &mut Witness,
        budget: &mut usize,
        check: &mut dyn FnMut(usize, &Witness) -> bool,
    ) -> bool {
        if i == missing.len() {
            return true;
        }
        let c = missing[i];
        for o in b.domain(c).iter() {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            if b.distinct(c).iter().any(|&d| rep_value(b, w, d) == Some(o)) {
                continue;
            }
            w.set(c, Some(o));
            if at[i].iter().all(|&s| check(s, w)) && search(i + 1, missing, at, b, w, budget, check)
            {
                return true;
            }
        }
        w.set(c, None);
        false
    }
    let mut check = |s: usize, w: &Witness| holds(&specs[s], w) == Some(true);
    search(0, &missing, &at, b, &mut w, &mut budget, &mut check).then_some(w)
}

/// A class's representative (following merges).
fn rep_class(b: &LBindings, c: ClassId) -> ClassId {
    b.representative(c)
}

/// The value of a class: its constant, else the witness's value for its
/// representative.
fn rep_value(b: &LBindings, w: &Witness, c: ClassId) -> Option<Object> {
    let r = b.representative(c);
    b.value(r).or_else(|| w.get(r))
}

/// A solution of a plan's binding constraints: an object per unbound class
/// id (bound classes read their constant). Persistent, so a child's
/// solution shares every unchanged chunk with its parent's.
#[derive(Debug, Clone, Default)]
pub struct Witness(super::pvec::PVec<u32>);

impl Witness {
    const NONE: u32 = u32::MAX;

    /// Counts its chunks ([`super::memstat`]).
    pub fn walk(&self, m: &mut super::memstat::Mem) {
        self.0.walk(m, "witness", |_, _| {});
    }

    pub fn get(&self, c: ClassId) -> Option<Object> {
        self.0
            .get(c as usize)
            .copied()
            .filter(|&v| v != Self::NONE)
            .map(Object)
    }

    pub fn set(&mut self, c: ClassId, o: Option<Object>) {
        let v = o.map_or(Self::NONE, |o| o.0);
        while self.0.len() <= c as usize {
            if v == Self::NONE {
                return;
            }
            self.0.push(Self::NONE);
        }
        if self.0[c as usize] != v {
            *self.0.get_mut(c as usize) = v;
        }
    }
}

/// The plan without threats that no longer threaten; the same plan when
/// every threat still does.
pub fn without_stale_threats(ctx: &Ctx, plan: Rc<Plan>) -> Rc<Plan> {
    let stale: Vec<(Threat, Option<bool>)> = chain::iter(&plan.threats)
        .filter_map(
            |t| match threat_kind(ctx, &plan, t.step(), t.assign, &t.link) {
                Some(false) => None,
                kind => Some((*t, kind)),
            },
        )
        .collect();
    if stale.is_empty() {
        return plan;
    }
    let mut pruned = (*plan).clone();
    for (t, kind) in stale {
        pruned.threats = chain::remove(&pruned.threats, &t);
        pruned.num_threats -= 1;
        // A threat the guard now rules out stays, lazily.
        if kind == Some(true) {
            pruned.lazy = chain::cons(t, pruned.lazy.take());
        }
    }
    Rc::new(pruned)
}

/// Whether some threat that `child` added over `parent` has no resolution.
/// New threats are consed onto the front of the parent's list, so the walk
/// stops where the lists meet (or after `limit` threats).
pub fn new_threat_dead(ctx: &Ctx, child: &Plan, parent: &Plan, limit: usize) -> bool {
    let stop: Vec<*const chain::Chain<Threat>> = parent
        .threats
        .iter()
        .flat_map(|h| {
            [Rc::as_ptr(h)]
                .into_iter()
                .chain(h.tail.as_ref().map(Rc::as_ptr))
        })
        .collect();
    let mut node = child.threats.as_deref();
    let mut seen = 0;
    while let Some(n) = node {
        if stop.contains(&(n as *const _)) || seen == limit {
            break;
        }
        if count_threat_options(ctx, child, &n.head) == Some(0) {
            return true;
        }
        seen += 1;
        node = n.tail.as_deref();
    }
    false
}

/// Resolves, in place, every threat with at most one resolution left: none
/// kills the plan (`None`), one is applied, and stale threats are dropped.
/// Repeats while that changes something, at most `rounds` times. Each such
/// threat would otherwise be a search node with a single child. Forced
/// orderings are applied directly and the threat list is rebuilt once per
/// round; other forced resolutions go through [`refine_threat`].
pub fn force_threats(ctx: &Ctx, plan: Rc<Plan>, rounds: usize) -> Option<Rc<Plan>> {
    let mut plan = plan;
    for _ in 0..rounds {
        let mut current: Option<Plan> = None;
        let mut removed: Vec<Threat> = Vec::new();
        let mut to_lazy: Vec<Threat> = Vec::new();
        let threats: Vec<Threat> = chain::iter(&plan.threats).copied().collect();
        for t in threats {
            let p: &Plan = current.as_ref().unwrap_or(&plan);
            let link = &t.link;
            let w = t.step();
            match threat_kind(ctx, p, w, t.assign, link) {
                Some(false) => {}
                kind => {
                    if kind == Some(true) {
                        to_lazy.push(t);
                    }
                    removed.push(t);
                    continue;
                }
            }
            let Some(n) = count_threat_options(ctx, p, &t) else {
                removed.push(t);
                continue;
            };
            match n {
                0 => return None,
                1 => {
                    let demote = link.producer() != INIT_ID
                        && p.orderings.possibly_before(
                            w,
                            StepTime::AtEnd,
                            link.producer(),
                            StepTime::AtStart,
                        );
                    let promote = link.consumer() != GOAL_ID
                        && p.orderings.possibly_before(
                            link.consumer(),
                            StepTime::AtEnd,
                            w,
                            StepTime::AtStart,
                        );
                    let ordering = if demote {
                        Some(before(w, link.producer()))
                    } else if promote {
                        Some(before(link.consumer(), w))
                    } else {
                        None
                    };
                    match ordering {
                        Some(o) => {
                            let orderings = p.orderings.refine(o)?;
                            let mut next = current.take().unwrap_or_else(|| (*plan).clone());
                            next.orderings = orderings;
                            current = Some(next);
                            removed.push(t);
                        }
                        None => {
                            // Separation or agreement: refine (it removes `t`).
                            let mut children = refine_threat(ctx, p, t, None);
                            match children.len() {
                                0 => return None,
                                1 => current = Some(children.pop().unwrap().1),
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        // Lazy threats: only forced orderings and dead ends, never refined.
        let mut lazy_gone: Vec<Threat> = Vec::new();
        let lazy: Vec<Threat> = chain::iter(&plan.lazy).copied().collect();
        for t in lazy {
            let p: &Plan = current.as_ref().unwrap_or(&plan);
            let link = &t.link;
            let w = t.step();
            if !threatens_raw(ctx, p, w, t.assign, link) {
                lazy_gone.push(t);
                continue;
            }
            match count_lazy_options(ctx, p, &t) {
                None => lazy_gone.push(t),
                Some(0) => return None,
                Some(1) => {
                    let demote = link.producer() != INIT_ID
                        && p.orderings.possibly_before(
                            w,
                            StepTime::AtEnd,
                            link.producer(),
                            StepTime::AtStart,
                        );
                    let promote = link.consumer() != GOAL_ID
                        && p.orderings.possibly_before(
                            link.consumer(),
                            StepTime::AtEnd,
                            w,
                            StepTime::AtStart,
                        );
                    let ordering = if demote {
                        Some(before(w, link.producer()))
                    } else if promote {
                        Some(before(link.consumer(), w))
                    } else {
                        None
                    };
                    if let Some(o) = ordering {
                        let orderings = p.orderings.refine(o)?;
                        let mut next = current.take().unwrap_or_else(|| (*plan).clone());
                        next.orderings = orderings;
                        current = Some(next);
                        lazy_gone.push(t);
                    }
                }
                Some(_) => {}
            }
        }
        if current.is_none() && removed.is_empty() && lazy_gone.is_empty() {
            break;
        }
        let mut next = current.unwrap_or_else(|| (*plan).clone());
        if !removed.is_empty() {
            let gone: std::collections::HashSet<Threat> = removed.into_iter().collect();
            // Only the prefix up to the last removed threat is copied; the
            // rest stays shared with the parent.
            let (kept, n) = chain::retain(&next.threats, |t| !gone.contains(t));
            next.threats = kept;
            next.num_threats = n;
        }
        if !lazy_gone.is_empty() {
            let gone: std::collections::HashSet<Threat> = lazy_gone.into_iter().collect();
            next.lazy = chain::retain(&next.lazy, |t| !gone.contains(t)).0;
        }
        for t in to_lazy {
            next.lazy = chain::cons(t, next.lazy.take());
        }
        plan = Rc::new(next);
    }
    Some(plan)
}

/// Failed-literal probing over the threats. For each remaining threat, each
/// resolution [`refine_threat`] offers is tried and the result forced
/// ([`force_threats`]); a resolution that forcing kills is eliminated. With
/// none left the plan has no completion (`None`); with one left it is
/// applied. The resolutions are disjoint and exhaustive and forcing discards
/// no completion, so every completion of the plan is a completion of the
/// result. Repeats while that applies a resolution, within `probes` probes.
pub fn probe_threats(ctx: &Ctx, plan: Rc<Plan>, probes: usize, rounds: usize) -> Option<Rc<Plan>> {
    let mut plan = plan;
    let mut probes = probes;
    'restart: loop {
        let threats: Vec<Threat> = chain::iter(&plan.threats).copied().collect();
        for t in threats {
            if probes == 0 {
                return Some(plan);
            }
            let children = refine_threat(ctx, &plan, t, None);
            if children.len() < 2 {
                continue;
            }
            let mut survivor = None;
            let mut survivors = 0;
            for (_, child) in children {
                if probes == 0 {
                    return Some(plan);
                }
                probes -= 1;
                if let Some(forced) = force_threats(ctx, Rc::new(child), rounds) {
                    survivors += 1;
                    if survivors > 1 {
                        break;
                    }
                    survivor = Some(forced);
                }
            }
            match survivors {
                0 => return None,
                1 => {
                    plan = survivor.expect("one survivor");
                    continue 'restart;
                }
                _ => {}
            }
        }
        return Some(plan);
    }
}

/// Children resolving a threat, or the plan without it when the threat is no
/// longer possible. With `only`, just the child that choice names.
pub fn refine_threat(ctx: &Ctx, plan: &Plan, threat: Threat, only: Option<Choice>) -> Children {
    let base = plan.without_threat(threat);
    let link = threat.link;
    let w = threat.step();
    if !threatens(ctx, &base, w, threat.assign, &link) {
        return vec![(Choice::Drop, base)];
    }
    let wanted = |c: Choice| only.is_none_or(|o| o == c);
    let mut out = Vec::new();
    let f = ctx.condition(&base, link.consumer(), link.cond).clone();
    let g = ctx.assignment(&base, w, threat.assign).clone();
    let c = link.consumer();
    // Children are pushed least promising first: ties go to the newest.
    // Agreement: the same instance receives the protected value.
    let mut cs = Vec::new();
    if !ctx.positive
        && wanted(Choice::Agree)
        && unifier(&g, w, &f, c, &mut cs)
        && !matches!(f.value, LValue::None)
    {
        if let Some(bindings) = constrain(ctx, &base.bindings, &cs) {
            let mut child = base.clone();
            child.bindings = bindings;
            if let Some(bindings) = propagate_statics(ctx, &child) {
                child.bindings = bindings;
                out.push((Choice::Agree, child));
            }
        }
    }
    // Demotion: before the producer.
    if wanted(Choice::Demote) && link.producer() != INIT_ID {
        if let Some(orderings) = base.orderings.refine(before(w, link.producer())) {
            let mut child = base.clone();
            child.orderings = orderings;
            out.push((Choice::Demote, child));
        }
    }
    // Promotion: after the consumer.
    if wanted(Choice::Promote) && link.consumer() != GOAL_ID {
        if let Some(orderings) = base.orderings.refine(before(link.consumer(), w)) {
            let mut child = base.clone();
            child.orderings = orderings;
            out.push((Choice::Promote, child));
        }
    }
    // Separation on the first differing position, first position last.
    for i in (0..f.inv.len()).rev() {
        if !wanted(Choice::Separate(i as u8)) {
            continue;
        }
        let mut cs: Vec<Constraint> = (0..i).map(|j| (g.inv[j], w, f.inv[j], c, true)).collect();
        cs.push((g.inv[i], w, f.inv[i], c, false));
        if let Some(bindings) = constrain(ctx, &base.bindings, &cs) {
            let mut child = base.clone();
            child.bindings = bindings;
            if let Some(bindings) = propagate_statics(ctx, &child) {
                child.bindings = bindings;
                out.push((Choice::Separate(i as u8), child));
            }
        }
    }
    out
}

/// Most instance tuples [`count_refinements`] enumerates for a condition on
/// `none`.
const NONE_COUNT_LIMIT: usize = 256;

/// Supporters of an open condition whose unifier is consistent, counted up to
/// `limit`: an upper bound on its refinements, for ZLIFO selection.
pub fn count_refinements(ctx: &Ctx, plan: &Plan, open: Open, limit: usize) -> usize {
    count_refinements_with(ctx, plan, open, limit, true)
}

/// As [`count_refinements`]; without `new_steps`, new-step supporters are
/// not counted.
pub fn count_refinements_with(
    ctx: &Ctx,
    plan: &Plan,
    open: Open,
    limit: usize,
    new_steps: bool,
) -> usize {
    let fact = ctx.condition(plan, open.consumer(), open.cond);
    let c = open.consumer();
    let mut count = 0;
    let mut cs = Vec::new();
    let consistent = |cs: &[Constraint]| consistent(&plan.bindings, cs);
    let part = match &fact.value {
        LValue::None => None,
        LValue::Part { part, .. } => Some(*part),
    };
    // Writers whose value kind (and part) differs from the condition's have
    // no unifier.
    let writers: &[NewWriter] = if new_steps {
        ctx.new_writers
            .get(fact.var as usize)
            .and_then(|by_part| by_part.iter().find(|(p, _)| *p == part))
            .map_or(&[], |(_, ws)| ws.as_slice())
    } else {
        &[]
    };
    if !writers.is_empty() {
        // As `unifier` then `new_step_compatible` for each writer: every
        // equality's sides must intersect. The consumer's sides are the
        // same for every writer.
        let b = &plan.bindings;
        let resolve = |t: &Term| match b.resolve(*t, c) {
            Resolved::Object(o) => PlanSide::Object(o),
            Resolved::Class(k) => PlanSide::Domain(b.domain(k)),
        };
        let inv: Vec<PlanSide> = fact.inv.iter().map(resolve).collect();
        let args: Vec<PlanSide> = match &fact.value {
            LValue::None => Vec::new(),
            LValue::Part { args, .. } => args.iter().map(resolve).collect(),
        };
        let meets = |w: &NewSide, p: &PlanSide| match (*w, *p) {
            (NewSide::Object(a), PlanSide::Object(o)) => a == o,
            (NewSide::Object(a), PlanSide::Domain(d)) => d.contains(a),
            (NewSide::Var(v), PlanSide::Object(o)) => ctx.var_sets[v as usize].contains(o),
            (NewSide::Var(v), PlanSide::Domain(d)) => ctx.var_sets[v as usize].intersects(d),
        };
        for writer in writers {
            if writer.inv.iter().zip(&inv).all(|(w, p)| meets(w, p))
                && writer.args.iter().zip(&args).all(|(w, p)| meets(w, p))
            {
                count += 1;
                if count >= limit {
                    return count;
                }
            }
        }
    }
    for w in 1..plan.num_steps() + 1 {
        if w == c
            || !plan
                .orderings
                .possibly_before(w, StepTime::AtEnd, c, StepTime::AtStart)
        {
            continue;
        }
        for assign in &ctx.schema_of(plan, w).assigns {
            cs.clear();
            if unifier(&assign.fact, w, fact, c, &mut cs) && consistent(&cs) {
                count += 1;
                if count >= limit {
                    return count;
                }
            }
        }
    }
    match &fact.value {
        // Initial support is one refinement: a table constraint.
        LValue::Part { part, .. } => {
            if ctx.init_rows.contains_key(&(fact.var, *part)) {
                count += 1;
            }
        }
        // Counting `none` instances needs enumeration; assume several.
        // One child per instance tuple without an initial value (as
        // `refine_open` makes them): counted when the tuples are few, else
        // their number bounds it.
        LValue::None => {
            let b = &plan.bindings;
            let domains: Vec<Vec<Object>> = fact
                .inv
                .iter()
                .map(|t| match b.resolve(*t, c) {
                    Resolved::Object(o) => vec![o],
                    Resolved::Class(k) => b.domain(k).iter().collect(),
                })
                .collect();
            let tuples = domains
                .iter()
                .try_fold(1usize, |acc, d| acc.checked_mul(d.len()));
            let initial = ctx.init_instances.get(&fact.var);
            match tuples {
                Some(n) if n <= NONE_COUNT_LIMIT => {
                    let mut index = vec![0usize; domains.len()];
                    let mut tuple: Vec<Object> = Vec::with_capacity(domains.len());
                    for _ in 0..n {
                        tuple.clear();
                        tuple.extend(index.iter().zip(&domains).map(|(&i, d)| d[i]));
                        if !initial.is_some_and(|set| set.contains(tuple.as_slice())) {
                            count += 1;
                            if count >= limit {
                                return count;
                            }
                        }
                        for (i, d) in index.iter_mut().zip(&domains) {
                            *i += 1;
                            if *i < d.len() {
                                break;
                            }
                            *i = 0;
                        }
                    }
                }
                Some(n) => count = count.saturating_add(n),
                None => count = usize::MAX,
            }
        }
    }
    count
}

/// Whether an existing step that may precede the consumer has an assignment
/// the bindings already equate with the open condition (reuse for ADD). Mere
/// unifiability would let one unbound step discount every condition it might
/// support, though it supports only one instance.
pub fn reusable(ctx: &Ctx, plan: &Plan, open: Open) -> bool {
    let fact = ctx.condition(plan, open.consumer(), open.cond);
    let c = open.consumer();
    let b = &plan.bindings;
    let mut cs = Vec::new();
    for w in 1..plan.num_steps() + 1 {
        if w == c
            || !plan
                .orderings
                .possibly_before(w, StepTime::AtEnd, c, StepTime::AtStart)
        {
            continue;
        }
        for assign in &ctx.schema_of(plan, w).assigns {
            cs.clear();
            if unifier(&assign.fact, w, fact, c, &mut cs)
                && cs
                    .iter()
                    .all(|&(l, ls, r, rs, _)| b.terms_equal(l, ls, r, rs))
            {
                return true;
            }
        }
    }
    false
}

/// A threat no separation or agreement can remove: the instances are already
/// co-designated and the values certainly differ. Others are postponed until
/// the bindings decide them (VHPOP's delayed separable threats).
pub fn definite(ctx: &Ctx, plan: &Plan, threat: &Threat) -> bool {
    let link = &threat.link;
    let w = threat.step();
    let c = link.consumer();
    let f = ctx.condition(plan, c, link.cond);
    let g = ctx.assignment(plan, w, threat.assign);
    let b = &plan.bindings;
    if !f
        .inv
        .iter()
        .zip(&g.inv)
        .all(|(t, u)| b.terms_equal(*u, w, *t, c))
    {
        return false;
    }
    if ctx.positive {
        return true;
    }
    match (&f.value, &g.value) {
        (LValue::Part { part: p, args: a }, LValue::Part { part: q, args: x }) if p == q => {
            a.iter().zip(x).any(|(y, v)| {
                matches!(
                    (b.binding(*y, c), b.binding(*v, w)),
                    (Term::Object(o1), Term::Object(o2)) if o1 != o2
                )
            })
        }
        _ => true,
    }
}

/// Generalised arc consistency over the steps' static atoms and over the
/// initial-state links (their tuple must be an initial fact), per equality
/// class, then Hall's condition over distinct classes. The narrowed domains
/// are written back to the bindings, which binds classes left with one
/// object; that may narrow distinct classes, so the pass repeats until
/// nothing changes. `None` when some constraint has no supporting row.
pub fn propagate_statics(ctx: &Ctx, plan: &Plan) -> Option<LBindings> {
    let mut bindings = plan.bindings.clone();
    loop {
        // Only constraints over classes changed since the last propagation
        // can have lost support: the parent's domains are already narrowed.
        let dirty: crate::fasthash::FastSet<ClassId> = bindings.take_dirty().into_iter().collect();
        if dirty.is_empty() {
            break;
        }
        let narrowed = narrow(ctx, plan, &bindings, &dirty)?;
        for (class, domain) in narrowed {
            if !bindings.restrict(class, &domain) {
                return None;
            }
        }
    }
    // Negated statics, once decided (positive ones are table constraints).
    for step in 1..=plan.num_steps() {
        for atom in &ctx.schema_of(plan, step).negated_statics {
            let terms: Vec<Term> = atom
                .terms
                .iter()
                .map(|t| bindings.binding(*t, step))
                .collect();
            if terms.iter().all(|t| t.object())
                && ctx.statics.contains(&Atom {
                    predicate: atom.predicate,
                    terms,
                })
            {
                return None;
            }
        }
    }
    Some(bindings)
}

/// One arc-consistency fixpoint under `b`, starting from the constraints
/// over `dirty` classes: the classes whose domains shrank, with their new
/// domains, or `None` when inconsistent. Constraints are only materialised
/// when active or reached through a shrinking domain.
fn narrow(
    ctx: &Ctx,
    plan: &Plan,
    b: &LBindings,
    dirty: &crate::fasthash::FastSet<ClassId>,
) -> Option<Vec<(ClassId, ObjSet)>> {
    use crate::fasthash::FastMap;
    // Constraint specifications, borrowed: a static atom of a step or an
    // initial-state link (its variable's instance and value arguments).
    struct Spec<'t> {
        inv: &'t [Term],
        args: &'t [Term],
        step: usize,
        table: &'t Table,
    }
    let empty = Table::default();
    let mut specs: Vec<Spec> = Vec::new();
    for step in 1..=plan.num_steps() {
        for atom in &ctx.schema_of(plan, step).statics {
            specs.push(Spec {
                inv: &atom.terms,
                args: &[],
                step,
                table: ctx.static_tables.get(&atom.predicate).unwrap_or(&empty),
            });
        }
    }
    for link in chain::iter(&plan.links) {
        if link.producer() != INIT_ID {
            continue;
        }
        let f = ctx.condition(plan, link.consumer(), link.cond);
        if let LValue::Part { part, args } = &f.value {
            specs.push(Spec {
                inv: &f.inv,
                args,
                step: link.consumer(),
                table: &ctx.init_rows[&(f.var, *part)],
            });
        }
    }
    // Each spec's variable classes, resolved once: `classes[offsets[i]..
    // offsets[i + 1]]` in term order.
    let mut classes: Vec<ClassId> = Vec::new();
    let mut offsets: Vec<u32> = Vec::with_capacity(specs.len() + 1);
    offsets.push(0);
    for spec in &specs {
        for t in spec.inv.iter().chain(spec.args) {
            if let Term::Variable(v) = t {
                classes.push(b.class(*v, spec.step));
            }
        }
        offsets.push(classes.len() as u32);
    }
    let classes_of = |index: usize| &classes[offsets[index] as usize..offsets[index + 1] as usize];
    let terms_of = |index: usize| -> Vec<Resolved> {
        let spec = &specs[index];
        let mut cs = classes_of(index).iter();
        spec.inv
            .iter()
            .chain(spec.args)
            .map(|t| match t {
                Term::Object(o) => Resolved::Object(*o),
                Term::Variable(_) => {
                    let c = *cs.next().expect("a class per variable");
                    match b.value(c) {
                        Some(o) => Resolved::Object(o),
                        None => Resolved::Class(c),
                    }
                }
            })
            .collect()
    };
    let touches =
        |index: usize, pred: &dyn Fn(ClassId) -> bool| classes_of(index).iter().any(|c| pred(*c));
    let object = |t: &Resolved| match t {
        Resolved::Object(o) => Some(*o),
        Resolved::Class(_) => None,
    };
    // Materialised constraints by spec index, and the worklist.
    let mut built: Vec<Option<Vec<Resolved>>> = vec![None; specs.len()];
    let mut queued: Vec<bool> = vec![false; specs.len()];
    let mut is_dirty: Vec<bool> = vec![false; b.num_classes()];
    for &k in dirty {
        is_dirty[k as usize] = true;
    }
    let mut worklist: Vec<usize> = Vec::new();
    let mut domains: FastMap<ClassId, ObjSet> = FastMap::default();
    for index in 0..specs.len() {
        if !touches(index, &|k| is_dirty[k as usize]) {
            continue;
        }
        let terms = terms_of(index);
        if terms.iter().all(|t| object(t).is_some()) {
            let ground: Vec<Object> = terms.iter().filter_map(object).collect();
            if !specs[index].table.contains(&ground) {
                return None;
            }
            continue;
        }
        built[index] = Some(terms);
        queued[index] = true;
        worklist.push(index);
    }
    let mut support: Vec<ObjSet> = Vec::new();
    let mut scratch: Vec<u32> = Vec::new();
    let mut seen: Vec<(ClassId, Object)> = Vec::new();
    while let Some(index) = worklist.pop() {
        queued[index] = false;
        let table = specs[index].table;
        let terms = built[index].clone().expect("a queued constraint is built");
        for t in &terms {
            if let Resolved::Class(k) = t {
                domains.entry(*k).or_insert_with(|| b.domain(*k).clone());
            }
        }
        // Candidate rows: the shortest index list over bound positions or a
        // small domain's objects, else every row.
        let mut bound: Option<&[u32]> = None;
        for (i, t) in terms.iter().enumerate() {
            if let Resolved::Object(o) = t {
                let list = table.with(i, *o);
                if bound.is_none_or(|l| list.len() < l.len()) {
                    bound = Some(list);
                }
            }
        }
        let mut gathered = false;
        if bound.is_none() {
            let mut best: Option<(usize, usize)> = None;
            for (i, t) in terms.iter().enumerate() {
                if let Resolved::Class(k) = t {
                    // Estimating costs a lookup per object: only for small
                    // domains, where gathering beats scanning every row.
                    if domains[k].len() > 64 {
                        continue;
                    }
                    let size: usize = domains[k].iter().map(|o| table.with(i, o).len()).sum();
                    if best.is_none_or(|(_, s)| size < s) {
                        best = Some((i, size));
                    }
                }
            }
            if let Some((i, size)) = best {
                if size < table.rows.len() {
                    let Resolved::Class(k) = terms[i] else {
                        unreachable!()
                    };
                    scratch.clear();
                    scratch.extend(
                        domains[&k]
                            .iter()
                            .flat_map(|o| table.with(i, o).iter().copied()),
                    );
                    scratch.sort_unstable();
                    gathered = true;
                }
            }
        }
        let rows: Box<dyn Iterator<Item = u32> + '_> = match (bound, gathered) {
            (Some(list), _) => Box::new(list.iter().copied()),
            (None, true) => Box::new(scratch.iter().copied()),
            (None, false) => Box::new(0..table.rows.len() as u32),
        };
        // Reuse the support sets: clear rather than reallocate.
        while support.len() < terms.len() {
            support.push(ObjSet::new(ctx.num_objects));
        }
        for set in support.iter_mut().take(terms.len()) {
            set.clear();
        }
        let mut any = false;
        'rows: for r in rows {
            let row = &table.rows[r as usize];
            seen.clear();
            for (i, t) in terms.iter().enumerate() {
                match t {
                    Resolved::Object(o) => {
                        if row[i] != *o {
                            continue 'rows;
                        }
                    }
                    Resolved::Class(k) => {
                        if !domains[k].contains(row[i]) {
                            continue 'rows;
                        }
                        if let Some((_, o)) = seen.iter().find(|(r, _)| r == k) {
                            if *o != row[i] {
                                continue 'rows;
                            }
                        } else {
                            seen.push((*k, row[i]));
                        }
                    }
                }
            }
            any = true;
            for (i, t) in terms.iter().enumerate() {
                if let Resolved::Class(_) = t {
                    support[i].insert(row[i]);
                }
            }
        }
        if !any {
            return None;
        }
        for (i, t) in terms.iter().enumerate() {
            let Resolved::Class(k) = *t else { continue };
            let domain = domains.get_mut(&k).unwrap();
            if !domain.intersect_with(&support[i]) {
                continue;
            }
            if domain.is_empty() {
                return None;
            }
            // Revisit every other constraint over this class.
            for other in 0..specs.len() {
                if other == index || queued[other] || !touches(other, &|c| c == k) {
                    continue;
                }
                let terms = built[other].get_or_insert_with(|| terms_of(other));
                if terms.iter().any(|t| object(t).is_none()) {
                    queued[other] = true;
                    worklist.push(other);
                }
            }
        }
    }
    if !distinct_feasible(b, &mut domains) {
        return None;
    }
    let mut narrowed: Vec<(ClassId, ObjSet)> = domains
        .into_iter()
        .filter(|(k, d)| d != b.domain(*k))
        .collect();
    narrowed.sort_by_key(|(k, _)| *k);
    Some(narrowed)
}

/// Whether the only consistent supporter would be a new step (no reuse, no
/// initial fact).
pub fn only_new_step(ctx: &Ctx, plan: &Plan, open: Open) -> bool {
    let fact = ctx.condition(plan, open.consumer(), open.cond);
    let c = open.consumer();
    let mut cs = Vec::new();
    for w in 1..plan.num_steps() + 1 {
        if w == c
            || !plan
                .orderings
                .possibly_before(w, StepTime::AtEnd, c, StepTime::AtStart)
        {
            continue;
        }
        for assign in &ctx.schema_of(plan, w).assigns {
            cs.clear();
            if unifier(&assign.fact, w, fact, c, &mut cs) && consistent(&plan.bindings, &cs) {
                return false;
            }
        }
    }
    if let LValue::None = fact.value {
        return false;
    }
    for (inv, value) in ctx
        .init_by_var
        .get(&fact.var)
        .map(|v| v.as_slice())
        .unwrap_or(&[])
    {
        let ground = LFact {
            var: fact.var,
            inv: inv.iter().map(|o| Term::Object(*o)).collect(),
            value: value.clone(),
        };
        cs.clear();
        if unifier(&ground, INIT_ID, fact, c, &mut cs) && consistent(&plan.bindings, &cs) {
            return false;
        }
    }
    true
}

/// Resolutions of a threat that are consistent on their own: demotion,
/// promotion, separation (once), agreement. Bindings are tested pairwise
/// and static propagation is not run, so this bounds the children of
/// [`refine_threat`] from above. A threat
/// that is no longer possible counts as `None` (it is simply dropped).
pub fn count_threat_options(ctx: &Ctx, plan: &Plan, threat: &Threat) -> Option<usize> {
    ThreatProbe::new(ctx, plan, threat).options(ctx, &plan.bindings)
}

/// [`count_threat_options`] for a lazy threat ([`Plan::lazy`]): the guard
/// that made it lazy is not a resolution.
fn count_lazy_options(ctx: &Ctx, plan: &Plan, threat: &Threat) -> Option<usize> {
    let mut probe = ThreatProbe::new(ctx, plan, threat);
    probe.guard = false;
    probe.options(ctx, &plan.bindings)
}

/// The parts of [`count_threat_options`] that do not depend on bindings
/// (the two facts, the ordering window and the promote/demote options),
/// computed once so that the options under many candidate bindings cost
/// only codesignation tests ([`viable_values`]).
struct ThreatProbe<'c> {
    plan: &'c Plan,
    /// Whether [`guard_excludes`] removes the threat.
    guard: bool,
    assign: u16,
    w: usize,
    c: usize,
    f: &'c LFact,
    g: &'c LFact,
    /// `threatens` up to its binding tests.
    live: bool,
    /// Promotion and demotion options.
    ordered: usize,
}

impl<'c> ThreatProbe<'c> {
    fn new(ctx: &'c Ctx, plan: &'c Plan, threat: &Threat) -> Self {
        let link = &threat.link;
        let w = threat.step();
        let c = link.consumer();
        let f = ctx.condition(plan, c, link.cond);
        let g = ctx.assignment(plan, w, threat.assign);
        let live = w != link.producer()
            && w != c
            && f.var == g.var
            && plan
                .orderings
                .possibly_after(w, StepTime::AtEnd, link.producer(), StepTime::AtEnd)
            && plan
                .orderings
                .possibly_before(w, StepTime::AtEnd, c, StepTime::AtStart);
        let mut ordered = 0;
        if live {
            if link.producer() != INIT_ID
                && plan.orderings.possibly_before(
                    w,
                    StepTime::AtEnd,
                    link.producer(),
                    StepTime::AtStart,
                )
            {
                ordered += 1;
            }
            if c != GOAL_ID
                && plan
                    .orderings
                    .possibly_before(c, StepTime::AtEnd, w, StepTime::AtStart)
            {
                ordered += 1;
            }
        }
        ThreatProbe {
            plan,
            guard: true,
            assign: threat.assign,
            w,
            c,
            f,
            g,
            live,
            ordered,
        }
    }

    /// What [`viable_values`] needs under bindings `b`: `None` when the
    /// threat no longer threatens, else whether it has no resolution left.
    /// Equivalent to testing `options(..) == Some(0)`, but a threat with an
    /// ordering option can never be dead, so its separation tests are
    /// skipped.
    fn dead_under(&self, ctx: &Ctx, b: &LBindings) -> Option<bool> {
        if self.ordered > 0 {
            return self.threatens_under(ctx, b).then_some(false);
        }
        self.options(ctx, b).map(|n| n == 0)
    }

    /// The binding tests of [`threatens`].
    fn threatens_under(&self, ctx: &Ctx, b: &LBindings) -> bool {
        let (w, c, f, g) = (self.w, self.c, self.f, self.g);
        if !self.live
            || !f
                .inv
                .iter()
                .zip(&g.inv)
                .all(|(t, u)| b.terms_can_equal(*u, w, *t, c))
        {
            return false;
        }
        if self.guard && guard_excludes(ctx, self.plan, b, w, self.assign, f, c) {
            return false;
        }
        if ctx.positive {
            return true;
        }
        match (&f.value, &g.value) {
            (LValue::None, LValue::None) => false,
            (LValue::Part { part: p, args: a }, LValue::Part { part: q, args: x }) if p == q => {
                !a.iter().zip(x).all(|(y, v)| b.terms_equal(*v, w, *y, c))
            }
            _ => true,
        }
    }

    /// [`count_threat_options`] under bindings `b` (with the plan's
    /// orderings): `None` when the threat no longer threatens.
    fn options(&self, ctx: &Ctx, b: &LBindings) -> Option<usize> {
        if !self.threatens_under(ctx, b) {
            return None;
        }
        let (w, c, f, g) = (self.w, self.c, self.f, self.g);
        let mut n = self.ordered;
        // Separation counts once, as VHPOP's disjunctive separation goal does.
        // Pairwise tests, without building the bindings: an upper bound.
        let separable = (0..f.inv.len()).any(|i| {
            (0..i).all(|j| b.terms_can_equal(g.inv[j], w, f.inv[j], c))
                && !b.terms_equal(g.inv[i], w, f.inv[i], c)
        });
        if separable {
            n += 1;
        }
        let agrees = match (&f.value, &g.value) {
            _ if ctx.positive => false,
            (LValue::Part { part: p, args: a }, LValue::Part { part: q, args: x }) if p == q => {
                f.inv
                    .iter()
                    .zip(&g.inv)
                    .all(|(t, u)| b.terms_can_equal(*u, w, *t, c))
                    && a.iter()
                        .zip(x)
                        .all(|(y, v)| b.terms_can_equal(*v, w, *y, c))
            }
            _ => false,
        };
        if agrees {
            n += 1;
        }
        Some(n)
    }
}

/// Whether some step that may precede the consumer may write the condition's
/// instance to another value (VHPOP's unsafe open condition).
pub fn unsafe_open(ctx: &Ctx, plan: &Plan, open: Open) -> bool {
    let c = open.consumer();
    let f = ctx.condition(plan, c, open.cond);
    let b = &plan.bindings;
    (1..=plan.num_steps()).any(|w| {
        w != c
            && plan
                .orderings
                .possibly_before(w, StepTime::AtEnd, c, StepTime::AtStart)
            && ctx.schema_of(plan, w).assigns.iter().any(|a| {
                let g = &a.fact;
                g.var == f.var
                    && f.inv
                        .iter()
                        .zip(&g.inv)
                        .all(|(t, u)| b.terms_can_equal(*u, w, *t, c))
                    && match (&f.value, &g.value) {
                        (LValue::None, LValue::None) => false,
                        (LValue::Part { part: p, args: x }, LValue::Part { part: q, args: y })
                            if p == q =>
                        {
                            !x.iter().zip(y).all(|(s, t)| b.terms_equal(*t, w, *s, c))
                        }
                        _ => true,
                    }
            })
    })
}

/// Hall's condition on distinct classes: a set of pairwise distinct classes
/// needs at least as many objects as it has members. Sets are grown greedily
/// from each class over its distinct neighbours, so this is a sound but
/// incomplete all-different check (Younes & Simmons, AIPS 2002, note that
/// separation inequalities alone hide such conflicts).
fn distinct_feasible(
    b: &LBindings,
    domains: &mut crate::fasthash::FastMap<ClassId, ObjSet>,
) -> bool {
    let domain_of = |k: ClassId| -> &ObjSet { domains.get(&k).unwrap_or_else(|| b.domain(k)) };
    // Clique membership by class id; `hits` counts each clique member of a
    // candidate's distinct list once (the list may repeat a class).
    let mut in_clique: Vec<bool> = vec![false; b.num_classes()];
    let mut counted: Vec<u32> = vec![u32::MAX; b.num_classes()];
    let mut round: u32 = 0;
    for start in b.unbound_classes() {
        let adjacent: Vec<ClassId> = b
            .distinct(start)
            .iter()
            .copied()
            .filter(|&d| b.domain(d).len() > 1)
            .collect();
        // The clique has at most `1 + adjacent` members and covers at least
        // the start's domain: no violation possible when that is as large.
        if adjacent.is_empty() || domain_of(start).len() > adjacent.len() {
            continue;
        }
        let mut clique = vec![start];
        in_clique[start as usize] = true;
        let mut union = domain_of(start).clone();
        let mut infeasible = false;
        for u in adjacent {
            round += 1;
            let mut hits = 0;
            for &c in b.distinct(u) {
                if in_clique[c as usize] && counted[c as usize] != round {
                    counted[c as usize] = round;
                    hits += 1;
                }
            }
            if hits == clique.len() {
                clique.push(u);
                in_clique[u as usize] = true;
                union.union_with(domain_of(u));
                if clique.len() > union.len() {
                    infeasible = true;
                    break;
                }
            }
        }
        for &c in &clique {
            in_clique[c as usize] = false;
        }
        if infeasible {
            return false;
        }
    }
    true
}

/// Unbound step-parameter classes with their domains (two or more objects;
/// singletons are bound eagerly), smallest first, each with the domain after
/// value-symmetry breaking (the children worth trying).
pub fn binding_candidates(ctx: &Ctx, plan: &Plan) -> Vec<(ClassId, Vec<Object>, Vec<Object>)> {
    let b = &plan.bindings;
    let used = if ctx.symmetries.is_some() {
        used_objects(ctx, plan)
    } else {
        HashSet::new()
    };
    let mut out = Vec::new();
    for class in b.unbound_classes() {
        let domain: Vec<Object> = b.domain(class).iter().collect();
        if domain.len() >= 2 {
            let mut reduced = domain.clone();
            if let Some(symmetries) = &ctx.symmetries {
                break_symmetry(symmetries, &mut reduced, &used);
            }
            out.push((class, domain, reduced));
        }
    }
    out.sort_by_key(|(class, _, d)| (d.len(), *class));
    out
}

/// Children binding one class to each object of its domain.
pub fn refine_bind(ctx: &Ctx, plan: &Plan, class: ClassId, objects: &[Object]) -> Children {
    let mut out = Vec::new();
    // Ties go to the newest child: push in reverse so the first object is
    // tried first.
    for &o in objects.iter().rev() {
        let Some(bindings) = plan.bindings.bind(class, o) else {
            continue;
        };
        let mut child = plan.clone();
        child.bindings = bindings;
        if let Some(bindings) = propagate_statics(ctx, &child) {
            child.bindings = bindings;
            out.push((Choice::Bind(o), child));
        }
    }
    out
}

/// Classes appearing in a threat's instance or values.
pub fn threat_classes(ctx: &Ctx, plan: &Plan, threat: &Threat) -> Vec<ClassId> {
    let b = &plan.bindings;
    let link = &threat.link;
    let mut out = Vec::new();
    let mut add = |f: &LFact, step: usize| {
        let mut terms: Vec<Term> = f.inv.clone();
        if let LValue::Part { args, .. } = &f.value {
            terms.extend(args.iter().copied());
        }
        for t in terms {
            if let Resolved::Class(k) = b.resolve(t, step) {
                out.push(k);
            }
        }
    };
    add(
        ctx.condition(plan, link.consumer(), link.cond),
        link.consumer(),
    );
    add(
        ctx.assignment(plan, threat.step(), threat.assign),
        threat.step(),
    );
    out
}

/// Forward checking of a binding against threats: the objects of `class`
/// that leave every threat touching it with at least one repair, each with
/// the number of those threats that the binding removes outright (separated
/// or agreeing). Objects that kill a threat are pruned.
pub fn viable_values(
    ctx: &Ctx,
    plan: &Plan,
    class: ClassId,
    objects: &[Object],
    touching: &[Threat],
) -> Vec<(Object, usize)> {
    // Orderings do not change with a binding: only the codesignation tests
    // are repeated per object, on the bindings alone.
    let probes: Vec<ThreatProbe> = touching
        .iter()
        .map(|t| ThreatProbe::new(ctx, plan, t))
        .collect();
    let mut out = Vec::new();
    for &o in objects {
        let Some(bindings) = plan.bindings.bind(class, o) else {
            continue;
        };
        let mut removed = 0;
        let mut dead = false;
        for probe in &probes {
            match probe.dead_under(ctx, &bindings) {
                None => removed += 1,
                Some(true) => {
                    dead = true;
                    break;
                }
                Some(false) => {}
            }
        }
        if !dead {
            out.push((o, removed));
        }
    }
    out
}

/// Objects the plan already names: bound step parameters.
fn used_objects(ctx: &Ctx, plan: &Plan) -> HashSet<Object> {
    let mut used = HashSet::new();
    for step in 1..=plan.num_steps() {
        for v in &ctx.schema_of(plan, step).parameters {
            if let Term::Object(o) = plan.bindings.binding(Term::Variable(*v), step) {
                used.insert(o);
            }
        }
    }
    used
}

/// Keeps, of each class of interchangeable objects, the members the plan
/// already uses and the first unused one: binding to another unused member
/// yields a renaming of that child.
fn break_symmetry(
    symmetries: &crate::symmetry::ObjectSymmetries,
    domain: &mut Vec<Object>,
    used: &HashSet<Object>,
) {
    let mut first_unused: HashMap<usize, (usize, Object)> = HashMap::new();
    for &o in domain.iter() {
        if used.contains(&o) {
            continue;
        }
        if let Some((class, rank)) = symmetries.by_object(o) {
            let entry = first_unused.entry(class).or_insert((rank, o));
            if rank < entry.0 {
                *entry = (rank, o);
            }
        }
    }
    domain.retain(|o| {
        used.contains(o)
            || match symmetries.by_object(*o) {
                None => true,
                Some((class, _)) => first_unused[&class].1 == *o,
            }
    });
}

/// The plan with only the links `keep_link` accepts (the conditions of the
/// rest open again) and only the orderings `keep_order(a, b)` accepts, over
/// the same steps and bindings: a weaker set of constraints, for
/// generalising a nogood ([`super::learn`]). `keep_order` must accept a
/// transitively closed set of pairs, each consistent; its threats are
/// recomputed from the kept links.
pub fn restricted(
    ctx: &Ctx,
    base: &Plan,
    keep_link: impl Fn(&Link) -> bool,
    keep_order: impl Fn(usize, usize) -> bool,
) -> Option<Plan> {
    let n = base.num_steps();
    let mut orderings = Rc::new(BinaryOrderings::new());
    for s in 1..=n {
        orderings = orderings.refine_with_step(before(INIT_ID, s), s)?;
    }
    for a in 1..=n {
        for b in 1..=n {
            if a != b && keep_order(a, b) {
                orderings = orderings.refine(before(a, b))?;
            }
        }
    }
    let mut plan = base.clone();
    plan.orderings = orderings;
    plan.threats = None;
    plan.lazy = None;
    plan.num_threats = 0;
    let mut kept = Vec::new();
    for link in chain::iter(&base.links) {
        if keep_link(link) {
            kept.push(*link);
        } else {
            plan.opens.cons(Open::new(link.consumer(), link.cond));
            plan.num_opens += 1;
        }
    }
    plan.links = None;
    for link in kept.iter().rev() {
        plan.links = chain::cons(*link, plan.links.take());
    }
    for link in kept {
        // A kept link's producer must still precede its consumer.
        if !plan.orderings.possibly_before(
            link.producer(),
            StepTime::AtEnd,
            link.consumer(),
            StepTime::AtStart,
        ) {
            return None;
        }
        link_threats(ctx, &mut plan, link);
    }
    Some(plan)
}
