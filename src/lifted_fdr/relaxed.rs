//! The ground delete-relaxed task of a lifted FDR task.
//!
//! Facts are ground equalities `v(ō) = a`, including `none` values. Ground
//! actions are the instances of the rewritten schemas that relaxed
//! reachability from the initial state can apply (naive Datalog evaluation:
//! each round joins a schema's static atoms and value conditions against the
//! static tables and the facts reached so far). The result serves every node
//! of the search: LM-cut takes node-specific initial facts and goals.
//!
//! Soundness: a ground action of any sequential plan from the initial state
//! is relaxed-reachable, so it is in the task, and so are the facts it reads
//! and writes. A `none` assignment that a value assignment of the same action
//! overrides on the same ground instance is not an effect.

use crate::fasthash::{FastMap, FastSet};
use crate::lmcut::{RelaxedAction, RelaxedTask};
use crate::terms::{Object, Term, Variable};

use super::binds::Resolved;
use super::plan::{Ctx, Plan, GOAL_ID};
use super::task::{LFact, LSchema, LValue};

/// Costs inside the admissible heuristics are schema costs times `SCALE`, so
/// a landmark's weight `cost / a` is exact for every `a <= 6`.
pub const SCALE: u32 = 60;
/// Most ground actions [`Relaxed::build`] creates.
pub const GROUND_LIMIT: usize = 2_000_000;
/// Most ground facts one lifted fact may admit before it is treated as
/// unconstrained.
pub const ADMIT_LIMIT: usize = 512;

/// `var(inv) = value`; `None` is the `none` value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GroundFact {
    pub var: u32,
    pub inv: Vec<Object>,
    pub value: Option<(u16, Vec<Object>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BuildError {
    TooLarge {
        actions: usize,
        limit: usize,
    },
    /// One action's scaled cost does not fit 32 bits.
    CostRange,
    /// Costs along a relaxed path do not fit 32 bits.
    CostSum,
}

impl std::fmt::Display for BuildError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BuildError::TooLarge { limit, .. } => {
                write!(f, "relaxed grounding exceeds {limit} ground actions")
            }
            BuildError::CostRange => write!(f, "an action cost exceeds the scaled cost range"),
            BuildError::CostSum => write!(
                f,
                "action costs along a relaxed plan exceed the scaled cost range"
            ),
        }
    }
}

/// A fact as one slice, so lookups need no allocation: variable, value part
/// plus one (0 for `none`), instance objects, value objects.
/// An [`encode`]d key in one integer: its length, then each entry in 16
/// bits; `None` when it has more than 7 entries or an entry above 16 bits.
fn pack(key: &[u32]) -> Option<u128> {
    if key.len() > 7 {
        return None;
    }
    let mut packed = key.len() as u128;
    for &v in key {
        if v > u32::from(u16::MAX) {
            return None;
        }
        packed = (packed << 16) | u128::from(v);
    }
    Some(packed)
}

fn encode(fact: &GroundFact, out: &mut Vec<u32>) {
    out.clear();
    out.push(fact.var);
    out.push(fact.value.as_ref().map_or(0, |v| u32::from(v.0) + 1));
    out.extend(fact.inv.iter().map(|o| o.0));
    if let Some((_, args)) = &fact.value {
        out.extend(args.iter().map(|o| o.0));
    }
}

/// A relation with a per-position index.
#[derive(Default)]
pub(super) struct Rel {
    pub(super) rows: Vec<Vec<Object>>,
    pub(super) index: FastMap<(u8, Object), Vec<u32>>,
}

impl Rel {
    pub(super) fn push(&mut self, row: Vec<Object>) {
        let id = self.rows.len() as u32;
        for (i, o) in row.iter().enumerate() {
            self.index.entry((i as u8, *o)).or_default().push(id);
        }
        self.rows.push(row);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum RelKey {
    Static(crate::predicates::Predicate),
    Fluent(u32, u16),
}

#[cfg(test)]
thread_local! {
    /// Relaxed tasks built on this thread (tests check that lifted FDR's
    /// lifted lanes build none).
    pub static BUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub struct Relaxed {
    /// Fact 0 is always true; the others are ground facts.
    pub(crate) task: RelaxedTask,
    /// Ground action -> schema index.
    pub schema_of: Vec<u32>,
    /// The initial state: fact 0, initial values, and the `none` of every
    /// instance without an initial value that some fact names.
    pub initial: Vec<usize>,
    /// Schema cost times [`SCALE`], per ground action.
    pub costs: Vec<u32>,
    facts: Vec<GroundFact>,
    /// Fact ids by [`encode`]d fact, when some key does not [`pack`].
    ids: FastMap<Vec<u32>, usize>,
    /// Fact ids by [`pack`]ed key, when every key packs (then `ids` is
    /// empty).
    packed: Option<FastMap<u128, usize>>,
    /// Facts by variable and value part (`None` for `none`).
    by_part: FastMap<(u32, Option<u16>), Vec<usize>>,
    /// Schemas with a ground action.
    live: Vec<bool>,
    /// Ground actions per schema.
    pub actions_of: Vec<Vec<u32>>,
    /// Instances with an initial value, as variable then instance objects.
    valued: FastSet<Vec<u32>>,
    /// Each ground action's arguments (the schema's variables in order),
    /// kept only for the dead-plan check ([`super::dead`]); empty otherwise.
    pub action_args: Vec<Box<[Object]>>,
}

/// The fact that is always true: the `none` of an instance that has no
/// initial value and that no ground action reads or writes.
const ALWAYS: usize = 0;

struct Builder {
    rels: FastMap<RelKey, Rel>,
    facts: Vec<GroundFact>,
    ids: FastMap<GroundFact, usize>,
    initial: Vec<usize>,
    valued: FastSet<(u32, Vec<Object>)>,
}

impl Builder {
    /// Interns a fact; `true` when it is new.
    fn intern(&mut self, fact: GroundFact) -> (usize, bool) {
        if let Some(&id) = self.ids.get(&fact) {
            return (id, false);
        }
        let id = self.facts.len() + 1;
        match &fact.value {
            Some((part, args)) => {
                let mut row = fact.inv.clone();
                row.extend(args.iter().copied());
                self.rels
                    .entry(RelKey::Fluent(fact.var, *part))
                    .or_default()
                    .push(row);
            }
            None => {
                if !self.valued.contains(&(fact.var, fact.inv.clone())) {
                    self.initial.push(id);
                }
            }
        }
        self.ids.insert(fact.clone(), id);
        self.facts.push(fact);
        (id, true)
    }
}

pub(super) fn object(term: Term, base: u32, binding: &[Option<Object>]) -> Option<Object> {
    match term {
        Term::Object(o) => Some(o),
        Term::Variable(v) => binding[(v.0 - base) as usize],
    }
}

pub(super) fn ground_fact(fact: &LFact, base: u32, binding: &[Option<Object>]) -> GroundFact {
    let get = |t: &Term| object(*t, base, binding).expect("a bound term");
    GroundFact {
        var: fact.var,
        inv: fact.inv.iter().map(get).collect(),
        value: match &fact.value {
            LValue::None => None,
            LValue::Part { part, args } => Some((*part, args.iter().map(get).collect())),
        },
    }
}

/// One literal to join: a relation and the terms at its positions.
struct Literal {
    key: RelKey,
    terms: Vec<Term>,
}

pub(super) struct Join<'a> {
    pub(super) schema: &'a LSchema,
    literals: Vec<Literal>,
    types: Vec<Vec<Object>>,
    type_sets: Vec<super::objset::ObjSet>,
}

impl Join<'_> {
    /// Calls `emit` for every binding of the schema's variables that
    /// satisfies the joined literals, the variable types and the
    /// (in)equalities, until `emit` returns `false`.
    pub(super) fn run(
        &self,
        rels: &FastMap<RelKey, Rel>,
        emit: &mut dyn FnMut(&[Option<Object>]) -> bool,
    ) {
        let mut binding = vec![None; self.schema.var_count as usize];
        self.literal(0, rels, &mut binding, emit);
    }

    fn literal(
        &self,
        k: usize,
        rels: &FastMap<RelKey, Rel>,
        binding: &mut Vec<Option<Object>>,
        emit: &mut dyn FnMut(&[Option<Object>]) -> bool,
    ) -> bool {
        let Some(literal) = self.literals.get(k) else {
            return self.free(0, binding, emit);
        };
        let Some(rel) = rels.get(&literal.key) else {
            return true;
        };
        let base = self.schema.var_base;
        // The shortest posting list among bound positions.
        let mut postings: Option<&[u32]> = None;
        for (i, t) in literal.terms.iter().enumerate() {
            if let Some(o) = object(*t, base, binding) {
                let list = rel
                    .index
                    .get(&(i as u8, o))
                    .map_or(&[][..], |v| v.as_slice());
                if postings.is_none_or(|p| list.len() < p.len()) {
                    postings = Some(list);
                }
            }
        }
        let mut try_row = |row: &[Object], binding: &mut Vec<Option<Object>>| {
            let mut bound: Vec<usize> = Vec::new();
            let mut ok = true;
            for (t, o) in literal.terms.iter().zip(row) {
                match t {
                    Term::Object(c) => ok = c == o,
                    Term::Variable(v) => {
                        let slot = (v.0 - base) as usize;
                        match binding[slot] {
                            Some(b) => ok = b == *o,
                            None => {
                                if self.type_sets[slot].contains(*o) {
                                    binding[slot] = Some(*o);
                                    bound.push(slot);
                                } else {
                                    ok = false;
                                }
                            }
                        }
                    }
                }
                if !ok {
                    break;
                }
            }
            let more = !ok || self.literal(k + 1, rels, binding, emit);
            for slot in bound {
                binding[slot] = None;
            }
            more
        };
        match postings {
            Some(list) => list
                .iter()
                .all(|&r| try_row(&rel.rows[r as usize], binding)),
            None => rel.rows.iter().all(|row| try_row(row, binding)),
        }
    }

    fn free(
        &self,
        slot: usize,
        binding: &mut Vec<Option<Object>>,
        emit: &mut dyn FnMut(&[Option<Object>]) -> bool,
    ) -> bool {
        if slot == binding.len() {
            let base = self.schema.var_base;
            let eq = |(l, r): &(Term, Term)| object(*l, base, binding) == object(*r, base, binding);
            return !(self.schema.equalities.iter().all(eq)
                && !self.schema.inequalities.iter().any(eq))
                || emit(binding);
        }
        if binding[slot].is_some() {
            return self.free(slot + 1, binding, emit);
        }
        let mut more = true;
        for &o in &self.types[slot] {
            binding[slot] = Some(o);
            more = self.free(slot + 1, binding, emit);
            if !more {
                break;
            }
        }
        binding[slot] = None;
        more
    }
}

/// One join per schema over its statics and value conditions.
pub(super) fn make_joins<'a>(ctx: &'a Ctx) -> Vec<Join<'a>> {
    ctx.task
        .schemas
        .iter()
        .map(|schema| {
            let mut literals: Vec<Literal> = schema
                .statics
                .iter()
                .map(|a| Literal {
                    key: RelKey::Static(a.predicate),
                    terms: a.terms.clone(),
                })
                .collect();
            for c in &schema.conditions {
                if let LValue::Part { part, args } = &c.value {
                    let mut terms = c.inv.clone();
                    terms.extend(args.iter().copied());
                    literals.push(Literal {
                        key: RelKey::Fluent(c.var, *part),
                        terms,
                    });
                }
            }
            let type_sets: Vec<_> = (0..schema.var_count)
                .map(|i| ctx.type_set(Variable(schema.var_base + i)))
                .collect();
            Join {
                schema,
                literals,
                types: type_sets.iter().map(|s| s.iter().collect()).collect(),
                type_sets,
            }
        })
        .collect()
}

impl Relaxed {
    /// Grounds `ctx.task` by relaxed reachability, creating at most `limit`
    /// ground actions. Action arguments are kept when the dead-plan check is
    /// switched on (`POTOROO_LFDR_DEADH2`).
    pub fn build(ctx: &Ctx, limit: usize) -> Result<Relaxed, BuildError> {
        Self::build_with(ctx, limit, super::dead::Mode::from_env().is_some())
    }

    /// As [`Relaxed::build`]; `keep_args` keeps each action's arguments.
    pub fn build_with(ctx: &Ctx, limit: usize, keep_args: bool) -> Result<Relaxed, BuildError> {
        #[cfg(test)]
        BUILDS.with(|c| c.set(c.get() + 1));
        let task = ctx.task;
        let mut action_args: Vec<Box<[Object]>> = Vec::new();
        let mut b = Builder {
            rels: Default::default(),
            facts: Vec::new(),
            ids: Default::default(),
            initial: vec![ALWAYS],
            valued: Default::default(),
        };
        for (predicate, table) in &ctx.static_tables {
            let rel = b.rels.entry(RelKey::Static(*predicate)).or_default();
            for row in &table.rows {
                rel.push(row.clone());
            }
        }
        let mut init: Vec<_> = task.init.iter().collect();
        init.sort();
        for ((var, inv), _) in &init {
            b.valued.insert((*var, inv.clone()));
        }
        for ((var, inv), value) in init {
            if let LValue::Part { part, args } = value {
                let (id, _) = b.intern(GroundFact {
                    var: *var,
                    inv: inv.clone(),
                    value: Some((*part, args.iter().map(|t| t.as_object()).collect())),
                });
                b.initial.push(id);
            }
        }
        let joins = make_joins(ctx);
        let mut seen: FastSet<(u32, Vec<Object>)> = Default::default();
        let mut actions: Vec<RelaxedAction> = Vec::new();
        let mut schema_of: Vec<u32> = Vec::new();
        let mut costs: Vec<u32> = Vec::new();
        let mut changed = true;
        while changed {
            changed = false;
            for (index, join) in joins.iter().enumerate() {
                let schema = join.schema;
                let cost = u32::try_from(schema.cost)
                    .ok()
                    .and_then(|c| c.checked_mul(SCALE))
                    .ok_or(BuildError::CostRange)?;
                let mut found: Vec<Vec<Object>> = Vec::new();
                let mut over = false;
                join.run(&b.rels, &mut |binding| {
                    let args: Vec<Object> = binding.iter().map(|o| o.expect("bound")).collect();
                    if !seen.contains(&(index as u32, args.clone())) {
                        found.push(args);
                        over = seen.len() + found.len() > limit;
                    }
                    !over
                });
                if over {
                    return Err(BuildError::TooLarge {
                        actions: seen.len() + found.len(),
                        limit,
                    });
                }
                for args in found {
                    let binding: Vec<Option<Object>> = args.iter().map(|o| Some(*o)).collect();
                    let base = schema.var_base;
                    let ground_atom = |a: &crate::formula::Atom| crate::formula::Atom {
                        predicate: a.predicate,
                        terms: a
                            .terms
                            .iter()
                            .map(|t| Term::Object(object(*t, base, &binding).expect("bound")))
                            .collect(),
                    };
                    if schema
                        .negated_statics
                        .iter()
                        .any(|a| task.static_atoms.contains(&ground_atom(a)))
                    {
                        seen.insert((index as u32, args));
                        continue;
                    }
                    // `none` conditions: the instance has no initial value,
                    // or a reached action wrote `none` (its fact exists and
                    // is not initial only then).
                    let mut preconditions = Vec::new();
                    let mut ready = true;
                    for c in &schema.conditions {
                        let fact = ground_fact(c, base, &binding);
                        if fact.value.is_none() {
                            if b.valued.contains(&(fact.var, fact.inv.clone()))
                                && !b.ids.contains_key(&fact)
                            {
                                ready = false;
                                break;
                            }
                            preconditions.push(b.intern(fact).0);
                        } else {
                            preconditions
                                .push(*b.ids.get(&fact).expect("a joined fact is reached"));
                        }
                    }
                    if !ready {
                        // Retried next round, once the `none` is produced.
                        continue;
                    }
                    let kept = keep_args.then(|| args.clone().into_boxed_slice());
                    seen.insert((index as u32, args));
                    let writes: Vec<GroundFact> = schema
                        .assigns
                        .iter()
                        .map(|a| ground_fact(&a.fact, base, &binding))
                        .collect();
                    let mut effects = Vec::new();
                    for w in &writes {
                        let overridden = w.value.is_none()
                            && writes
                                .iter()
                                .any(|o| o.value.is_some() && o.var == w.var && o.inv == w.inv);
                        if overridden {
                            continue;
                        }
                        let (id, _) = b.intern(w.clone());
                        effects.push(id);
                    }
                    actions.push(RelaxedAction::new(preconditions, effects, cost));
                    action_args.extend(kept);
                    schema_of.push(index as u32);
                    costs.push(cost);
                    changed = true;
                }
            }
        }
        let mut by_part: FastMap<(u32, Option<u16>), Vec<usize>> = Default::default();
        for (i, fact) in b.facts.iter().enumerate() {
            by_part
                .entry((fact.var, fact.value.as_ref().map(|v| v.0)))
                .or_default()
                .push(i + 1);
        }
        let mut live = vec![false; task.schemas.len()];
        let mut actions_of = vec![Vec::new(); task.schemas.len()];
        for (action, &s) in schema_of.iter().enumerate() {
            live[s as usize] = true;
            actions_of[s as usize].push(action as u32);
        }
        let keyed: Vec<(Vec<u32>, usize)> = b
            .ids
            .into_iter()
            .map(|(fact, id)| {
                let mut key = Vec::new();
                encode(&fact, &mut key);
                (key, id)
            })
            .collect();
        let packed: Option<FastMap<u128, usize>> = keyed
            .iter()
            .map(|(key, id)| pack(key).map(|k| (k, *id)))
            .collect();
        let ids: FastMap<Vec<u32>, usize> = if packed.is_some() {
            FastMap::default()
        } else {
            keyed.into_iter().collect()
        };
        Ok(Relaxed {
            task: RelaxedTask::new(b.facts.len() + 1, actions)
                .map_err(|_| BuildError::CostRange)?,
            schema_of,
            initial: b.initial,
            costs,
            facts: b.facts,
            ids,
            packed,
            by_part,
            live,
            actions_of,
            valued: b
                .valued
                .into_iter()
                .map(|(var, inv)| {
                    std::iter::once(var)
                        .chain(inv.iter().map(|o| o.0))
                        .collect()
                })
                .collect(),
            action_args,
        })
    }

    /// The fact's id, or `None` when no plan can make it true.
    pub fn fact_id(&self, fact: &GroundFact) -> Option<usize> {
        let mut key = Vec::new();
        encode(fact, &mut key);
        self.key_id(&key, fact.inv.len())
    }

    /// As [`Relaxed::fact_id`], for an [`encode`]d fact with `arity`
    /// instance objects.
    fn key_id(&self, key: &[u32], arity: usize) -> Option<usize> {
        let found = match &self.packed {
            // Every fact's key packs, so a key that does not names no fact.
            Some(packed) => pack(key).and_then(|k| packed.get(&k).copied()),
            None => self.ids.get(key).copied(),
        };
        match found {
            Some(id) => Some(id),
            None if key[1] == 0 => {
                // `none` of an instance without an initial value that no
                // reached action names: always true.
                let instance: Vec<u32> = std::iter::once(key[0])
                    .chain(key[2..2 + arity].iter().copied())
                    .collect();
                (!self.valued.contains(&instance)).then_some(ALWAYS)
            }
            None => None,
        }
    }

    /// Number of ground facts (fact 0 excluded).
    #[cfg(test)]
    pub(super) fn num_facts(&self) -> usize {
        self.facts.len()
    }

    pub fn fact(&self, id: usize) -> Option<&GroundFact> {
        id.checked_sub(1).and_then(|i| self.facts.get(i))
    }

    /// Whether some ground action of `schema` is reachable.
    pub fn has_producer(&self, schema: u32) -> bool {
        self.live[schema as usize]
    }

    /// Per schema: whether some ground action of it is reachable.
    pub fn live(&self) -> &[bool] {
        &self.live
    }

    /// Every reachable fact of a variable's value part (`None`: `none`).
    pub fn facts_of(&self, var: u32, part: Option<u16>) -> &[usize] {
        self.by_part.get(&(var, part)).map_or(&[], |v| v.as_slice())
    }

    /// The reachable ground facts `fact`, scoped to `step`, admits under the
    /// plan's bindings: every ground fact it can equal in a solution is among
    /// them (class domains are respected, non-codesignation is not). `None`
    /// when there are more than `limit`, or too many candidates to check.
    pub fn admitted(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        step: usize,
        fact: &LFact,
        limit: usize,
    ) -> Option<Vec<usize>> {
        let mut out = Vec::new();
        self.admitted_into(
            ctx,
            plan,
            step,
            fact,
            limit,
            &mut AdmitScratch::default(),
            &mut out,
        )
        .then_some(out)
    }

    /// As [`Relaxed::admitted`], appending to `out` and reusing `scratch`;
    /// `false` (and `out` unchanged) for `None`.
    #[allow(clippy::too_many_arguments)]
    pub fn admitted_into(
        &self,
        _ctx: &Ctx,
        plan: &Plan,
        step: usize,
        fact: &LFact,
        limit: usize,
        scratch: &mut AdmitScratch,
        out: &mut Vec<usize>,
    ) -> bool {
        let b = &plan.bindings;
        let s = scratch;
        s.terms.clear();
        s.classes.clear();
        s.key.clear();
        s.key.push(fact.var);
        let (part, args): (Option<u16>, &[Term]) = match &fact.value {
            LValue::None => (None, &[]),
            LValue::Part { part, args } => (Some(*part), args),
        };
        s.key.push(part.map_or(0, |p| u32::from(p) + 1));
        for t in fact.inv.iter().chain(args) {
            let resolved = match t {
                Term::Object(o) => Resolved::Object(*o),
                // The goal has no step variables in the bindings.
                Term::Variable(_) if step == GOAL_ID => return false,
                Term::Variable(_) => b.resolve(*t, step),
            };
            match resolved {
                Resolved::Object(o) => s.key.push(o.0),
                Resolved::Class(k) => {
                    s.key.push(0);
                    if !s.classes.contains(&k) {
                        s.classes.push(k);
                    }
                }
            }
            s.terms.push(resolved);
        }
        let arity = fact.inv.len();
        let start = out.len();
        if s.classes.is_empty() {
            out.extend(self.key_id(&s.key, arity));
            return true;
        }
        let product = s
            .classes
            .iter()
            .try_fold(1usize, |acc, k| acc.checked_mul(b.domain(*k).len()));
        if product.is_some_and(|p| p <= limit) {
            if product == Some(0) {
                return true;
            }
            // Each class's domain, flattened, and the class of each term.
            s.domains.clear();
            s.domain_ends.clear();
            for k in &s.classes {
                s.domains.extend(b.domain(*k).iter());
                s.domain_ends.push(s.domains.len());
            }
            s.index.clear();
            s.index.resize(s.classes.len(), 0);
            loop {
                for (i, t) in s.terms.iter().enumerate() {
                    if let Resolved::Class(k) = t {
                        let c = s.classes.iter().position(|x| x == k).expect("listed");
                        let first = if c == 0 { 0 } else { s.domain_ends[c - 1] };
                        s.key[i + 2] = s.domains[first + s.index[c]].0;
                    }
                }
                // Distinct keys name distinct facts; only `ALWAYS` repeats.
                if let Some(id) = self.key_id(&s.key, arity) {
                    if id != ALWAYS || !out[start..].contains(&id) {
                        out.push(id);
                    }
                }
                let mut k = 0;
                loop {
                    if k == s.classes.len() {
                        return true;
                    }
                    s.index[k] += 1;
                    let first = if k == 0 { 0 } else { s.domain_ends[k - 1] };
                    if first + s.index[k] < s.domain_ends[k] {
                        break;
                    }
                    s.index[k] = 0;
                    k += 1;
                }
            }
        }
        // Too many combinations: filter the reachable facts of this part.
        // (A `none` that fact 0 stands for has no entry; give up on those.)
        let candidates = self.facts_of(fact.var, part);
        if part.is_none() || candidates.len() > limit.saturating_mul(16) {
            return false;
        }
        'facts: for &id in candidates {
            let ground = &self.facts[id - 1];
            let objects = ground
                .inv
                .iter()
                .chain(ground.value.iter().flat_map(|v| v.1.iter()));
            s.chosen.clear();
            for (t, o) in s.terms.iter().zip(objects) {
                match t {
                    Resolved::Object(c) => {
                        if c != o {
                            continue 'facts;
                        }
                    }
                    Resolved::Class(k) => {
                        if !b.domain(*k).contains(*o)
                            || s.chosen.iter().any(|(c, p)| c == k && p != o)
                        {
                            continue 'facts;
                        }
                        s.chosen.push((*k, *o));
                    }
                }
            }
            out.push(id);
            if out.len() - start > limit {
                out.truncate(start);
                return false;
            }
        }
        true
    }
}

/// Buffers [`Relaxed::admitted_into`] reuses between calls.
#[derive(Default)]
pub struct AdmitScratch {
    terms: Vec<Resolved>,
    classes: Vec<super::binds::ClassId>,
    key: Vec<u32>,
    domains: Vec<Object>,
    domain_ends: Vec<usize>,
    index: Vec<usize>,
    chosen: Vec<(super::binds::ClassId, Object)>,
}
