//! Value-token deficits for lifted FDR plans (the ground planner's `TADD`,
//! `src/token.rs` on `investigate/relax-vs-add`, lifted).
//!
//! A step that requires `v(t̄) = a` and overwrites `v(t̄)` ends one segment of
//! value `a`; no other step can end the same segment. So in any completion,
//! per fact, `destroyers + [goal] <= [init] + producers`. A shortfall among
//! committed steps must be met by new producers, each costing at least the
//! cheapest achiever.
//!
//! Lifted facts may differ only by unbound terms, so per-fact counts become a
//! matching: each destroyer (and competing goal) needs a distinct supply, an
//! initial value or a committed write that may unify with it and may precede
//! it. Destroyers left unmatched by a maximum matching need new producers in
//! every completion (orderings, bindings and other variables relaxed).

use super::binds::{LBindings, Resolved};
use super::plan::{Ctx, Plan, GOAL_ID};
use super::task::{LFact, LValue, LiftedTask};

/// `part` for a `none` value.
const NONE: u16 = u16::MAX;

/// Static per-task tables.
pub struct Tokens {
    /// Per schema: `(condition, assignment)` pairs where the step requires a
    /// value of an instance it overwrites (same variable, same instance terms).
    destroys: Vec<Vec<(usize, usize)>>,
    /// Cheapest schema writing each `(variable, part)`.
    repro: crate::fasthash::FastMap<(u32, u16), f32>,
    /// Per schema: its value assignments per `(variable, part)`.
    writes: Vec<Vec<((u32, u16), u32)>>,
    /// Buffers reused by [`Tokens::deficiencies`].
    scratch: std::cell::RefCell<Scratch>,
}

/// A [`Key`] whose terms live in [`Scratch::terms`]: `inv` at
/// `start..start + n_inv`, then `args`.
#[derive(Clone, Copy)]
struct FlatKey {
    var: u32,
    part: u16,
    n_inv: u16,
    n_args: u16,
    start: u32,
}

impl FlatKey {
    fn inv<'t>(&self, terms: &'t [Resolved]) -> &'t [Resolved] {
        &terms[self.start as usize..self.start as usize + self.n_inv as usize]
    }
    fn args<'t>(&self, terms: &'t [Resolved]) -> &'t [Resolved] {
        let from = self.start as usize + self.n_inv as usize;
        &terms[from..from + self.n_args as usize]
    }
    fn same(&self, other: &FlatKey, terms: &[Resolved]) -> bool {
        self.var == other.var
            && self.part == other.part
            && self.inv(terms) == other.inv(terms)
            && self.args(terms) == other.args(terms)
    }
    fn first(&self, terms: &[Resolved]) -> Option<crate::terms::Object> {
        match self.inv(terms).first() {
            Some(Resolved::Object(o)) => Some(*o),
            _ => None,
        }
    }
}

fn push_key(terms: &mut Vec<Resolved>, b: &LBindings, f: &LFact, step: usize) -> FlatKey {
    let start = terms.len() as u32;
    terms.extend(f.inv.iter().map(|t| b.resolve(*t, step)));
    let (part, n_args) = match &f.value {
        LValue::None => (NONE, 0),
        LValue::Part { part, args } => {
            terms.extend(args.iter().map(|t| b.resolve(*t, step)));
            (*part, args.len() as u16)
        }
    };
    FlatKey {
        var: f.var,
        part,
        n_inv: f.inv.len() as u16,
        n_args,
        start,
    }
}

fn flat_may_unify(b: &LBindings, terms: &[Resolved], k: &FlatKey, other: &FlatKey) -> bool {
    k.var == other.var
        && k.part == other.part
        && k.inv(terms)
            .iter()
            .zip(other.inv(terms))
            .all(|(x, y)| can_equal(b, *x, *y))
        && k.args(terms)
            .iter()
            .zip(other.args(terms))
            .all(|(x, y)| can_equal(b, *x, *y))
}

#[derive(Default)]
struct Scratch {
    terms: Vec<Resolved>,
    demands: Vec<(FlatKey, usize)>,
    supplies: Vec<(FlatKey, usize)>,
    vars: Vec<u32>,
    /// Supplies by `(variable, part, first instance object)`, then index.
    sorted: Vec<(u32, u16, Option<crate::terms::Object>, u32)>,
    edges: Vec<u32>,
    offsets: Vec<u32>,
    owner: Vec<u32>,
    seen: Vec<u32>,
}

/// A shortfall of `k` value tokens of `(var, part)`: every completion adds
/// steps that together write that value part at least `k` times.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Deficiency {
    pub var: u32,
    pub part: u16,
    pub k: u32,
}

#[cfg(test)]
#[derive(PartialEq)]
struct Key {
    var: u32,
    inv: Vec<Resolved>,
    part: u16,
    args: Vec<Resolved>,
}

#[cfg(test)]
fn key(b: &LBindings, f: &LFact, step: usize) -> Key {
    let (part, args) = match &f.value {
        LValue::None => (NONE, Vec::new()),
        LValue::Part { part, args } => (*part, args.iter().map(|t| b.resolve(*t, step)).collect()),
    };
    Key {
        var: f.var,
        inv: f.inv.iter().map(|t| b.resolve(*t, step)).collect(),
        part,
        args,
    }
}

fn can_equal(b: &LBindings, x: Resolved, y: Resolved) -> bool {
    match (x, y) {
        (Resolved::Object(a), Resolved::Object(c)) => a == c,
        (Resolved::Object(o), Resolved::Class(k)) | (Resolved::Class(k), Resolved::Object(o)) => {
            b.domain(k).contains(o)
        }
        (Resolved::Class(a), Resolved::Class(c)) => {
            a == c || (!b.distinct(a).contains(&c) && b.domain(a).intersects(b.domain(c)))
        }
    }
}

#[cfg(test)]
fn may_unify(b: &LBindings, k: &Key, other: &Key) -> bool {
    k.var == other.var
        && k.part == other.part
        && k.inv
            .iter()
            .zip(&other.inv)
            .all(|(x, y)| can_equal(b, *x, *y))
        && k.args
            .iter()
            .zip(&other.args)
            .all(|(x, y)| can_equal(b, *x, *y))
}

/// Whether the bindings prove two keys of one variable name different
/// instances: at some invariant position the terms cannot be equal.
#[cfg(test)]
fn provably_distinct(b: &LBindings, x: &Key, y: &Key) -> bool {
    x.inv.iter().zip(&y.inv).any(|(p, q)| !can_equal(b, *p, *q))
}

impl Tokens {
    pub fn new(task: &LiftedTask) -> Tokens {
        let mut destroys = Vec::with_capacity(task.schemas.len());
        let mut writes = Vec::with_capacity(task.schemas.len());
        let mut repro: crate::fasthash::FastMap<(u32, u16), f32> = Default::default();
        for schema in &task.schemas {
            let mut pairs = Vec::new();
            for (ci, c) in schema.conditions.iter().enumerate() {
                for (ai, a) in schema.assigns.iter().enumerate() {
                    if a.fact.var == c.var && a.fact.inv == c.inv && a.fact.value != c.value {
                        pairs.push((ci, ai));
                    }
                }
            }
            destroys.push(pairs);
            let mut counts: Vec<((u32, u16), u32)> = Vec::new();
            for a in &schema.assigns {
                if let LValue::Part { part, .. } = &a.fact.value {
                    match counts
                        .iter_mut()
                        .find(|(key, _)| *key == (a.fact.var, *part))
                    {
                        Some((_, n)) => *n += 1,
                        None => counts.push(((a.fact.var, *part), 1)),
                    }
                }
            }
            writes.push(counts);
            for a in &schema.assigns {
                let part = match &a.fact.value {
                    LValue::None => NONE,
                    LValue::Part { part, .. } => *part,
                };
                let cost = schema.cost as f32;
                let slot = repro.entry((a.fact.var, part)).or_insert(f32::INFINITY);
                if cost < *slot {
                    *slot = cost;
                }
            }
        }
        Tokens {
            destroys,
            repro,
            writes,
            scratch: Default::default(),
        }
    }

    /// Reproduction cost of the destroyers (and goals) that no distinct
    /// supply can serve, or infinity when one has no achiever. `charged` are
    /// the open conditions ADD already prices with a new producer, as
    /// `(consumer, condition)`.
    pub fn deficit(&self, ctx: &Ctx, plan: &Plan, charged: &[(usize, u16)]) -> f32 {
        let mut total = 0.0;
        for group in self.deficiencies(ctx, plan, charged, false) {
            let cost = self
                .repro
                .get(&(group.var, group.part))
                .copied()
                .unwrap_or(f32::INFINITY);
            if !cost.is_finite() {
                return f32::INFINITY;
            }
            total += group.k as f32 * cost;
        }
        total
    }

    /// Value assignments of `schema` to `(var, part)`.
    pub fn writes(&self, schema: u32, var: u32, part: u16) -> u32 {
        self.writes[schema as usize]
            .iter()
            .find(|(key, _)| *key == (var, part))
            .map_or(0, |(_, n)| *n)
    }

    /// Schemas with a value assignment to `(var, part)`, with how many.
    pub fn writers(&self, var: u32, part: u16) -> impl Iterator<Item = (u32, u32)> + '_ {
        self.writes
            .iter()
            .enumerate()
            .filter_map(move |(schema, list)| {
                list.iter()
                    .find(|(key, _)| *key == (var, part))
                    .map(|(_, n)| (schema as u32, *n))
            })
    }

    /// Per `(variable, part)`: the demands no distinct supply can serve,
    /// their number minus a maximum matching; groups with a shortfall only,
    /// sorted. A demand is a destroyer's required value (or a competing
    /// goal); it needs its own segment, an initial value or a committed
    /// write that may unify with it and may precede it.
    ///
    /// `strict` keeps two demands of one step in one group only when the
    /// bindings prove their instances distinct. Without it a step whose two
    /// destroyed instances co-designate in the solution is counted twice
    /// although it ends one segment, so only the strict count is a lower
    /// bound on the new writes every completion needs
    /// (`docs/lifted-fdr-tlmcut.md`, L2 and L3).
    pub fn deficiencies(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        charged: &[(usize, u16)],
        strict: bool,
    ) -> Vec<Deficiency> {
        let b = &plan.bindings;
        let mut scratch = self.scratch.borrow_mut();
        let Scratch {
            terms,
            demands,
            supplies,
            vars,
            sorted,
            edges,
            offsets,
            owner,
            seen,
        } = &mut *scratch;
        terms.clear();
        demands.clear();
        // Demands: (key, consumer step).
        for s in 1..=plan.num_steps() {
            let index = plan.bindings.steps()[s - 1] as usize;
            let schema = &ctx.task.schemas[index];
            let step_start = demands.len();
            for &(ci, ai) in &self.destroys[index] {
                let cond = &schema.conditions[ci];
                if cond.value == LValue::None
                    || charged.iter().any(|&(c, k)| c == s && k as usize == ci)
                {
                    continue;
                }
                let mark = terms.len();
                let k = push_key(terms, b, cond, s);
                let end = terms.len();
                // A write certainly equal to the required value ends nothing.
                let w = push_key(terms, b, &schema.assigns[ai].fact, s);
                let ends_nothing = w.same(&k, terms);
                terms.truncate(if ends_nothing { mark } else { end });
                if ends_nothing {
                    continue;
                }
                // One step ends one segment per ground instance: a second
                // demand of the same step counts only when its instance is
                // provably another.
                if strict
                    && demands[step_start..].iter().any(|(other, _)| {
                        other.var == k.var
                            && other.part == k.part
                            && !other
                                .inv(terms)
                                .iter()
                                .zip(k.inv(terms))
                                .any(|(p, q)| !can_equal(b, *p, *q))
                    })
                {
                    terms.truncate(mark);
                    continue;
                }
                demands.push((k, s));
            }
        }
        if demands.is_empty() {
            return Vec::new();
        }
        vars.clear();
        vars.extend(demands.iter().map(|(k, _)| k.var));
        vars.sort_unstable();
        vars.dedup();
        // Goals on a demanded variable compete for the same segments.
        for (gi, g) in ctx.task.goal.iter().enumerate() {
            // Goals are distinct ground facts (`LiftedTask::compile_goal`
            // removes repeats), so each is its own final segment. One with
            // variables has no step to resolve them in: left out.
            if !g.ground() {
                continue;
            }
            if g.value == LValue::None
                || vars.binary_search(&g.var).is_err()
                || charged
                    .iter()
                    .any(|&(c, k)| c == GOAL_ID && k as usize == gi)
            {
                continue;
            }
            let k = push_key(terms, b, g, GOAL_ID);
            demands.push((k, GOAL_ID));
        }
        // Supplies: (key, producer step or 0 for the initial state).
        supplies.clear();
        for &var in vars.iter() {
            for (inv, value) in ctx
                .init_by_var
                .get(&var)
                .map(|v| v.as_slice())
                .unwrap_or(&[])
            {
                if let LValue::Part { part, args } = value {
                    let start = terms.len() as u32;
                    terms.extend(inv.iter().map(|o| Resolved::Object(*o)));
                    terms.extend(args.iter().map(|t| Resolved::Object(t.as_object())));
                    let k = FlatKey {
                        var,
                        part: *part,
                        n_inv: inv.len() as u16,
                        n_args: args.len() as u16,
                        start,
                    };
                    supplies.push((k, super::plan::INIT_ID));
                }
            }
        }
        for s in 1..=plan.num_steps() {
            for a in &ctx.schema_of(plan, s).assigns {
                if a.fact.value != LValue::None && vars.binary_search(&a.fact.var).is_ok() {
                    let k = push_key(terms, b, &a.fact, s);
                    supplies.push((k, s));
                }
            }
        }
        // Edges: supplies sorted by variable, value part and first instance
        // object (`None` when unbound or absent); a demand bound there scans
        // its own and the unbound range, an unbound one every range of its
        // value. Then Kuhn's augmenting paths.
        sorted.clear();
        sorted.extend(
            supplies
                .iter()
                .enumerate()
                .map(|(j, (k, _))| (k.var, k.part, k.first(terms), j as u32)),
        );
        sorted.sort_unstable();
        let range =
            |var: u32, part: u16, first: Option<Option<crate::terms::Object>>| -> (usize, usize) {
                let lo = sorted.partition_point(|e| match first {
                    Some(f) => (e.0, e.1, e.2) < (var, part, f),
                    None => (e.0, e.1) < (var, part),
                });
                let hi = sorted.partition_point(|e| match first {
                    Some(f) => (e.0, e.1, e.2) <= (var, part, f),
                    None => (e.0, e.1) <= (var, part),
                });
                (lo, hi)
            };
        edges.clear();
        offsets.clear();
        offsets.push(0);
        for (d, consumer) in demands.iter() {
            let ranges = match d.first(terms) {
                Some(o) => [
                    range(d.var, d.part, Some(Some(o))),
                    range(d.var, d.part, Some(None)),
                ],
                None => [range(d.var, d.part, None), (0, 0)],
            };
            for (lo, hi) in ranges {
                for e in &sorted[lo..hi] {
                    let j = e.3 as usize;
                    let (k, producer) = &supplies[j];
                    if *producer != *consumer
                        && flat_may_unify(b, terms, d, k)
                        && (*producer == super::plan::INIT_ID
                            || plan.orderings.possibly_before(
                                *producer,
                                crate::orderings::StepTime::AtEnd,
                                *consumer,
                                crate::orderings::StepTime::AtStart,
                            ))
                    {
                        edges.push(j as u32);
                    }
                }
            }
            offsets.push(edges.len() as u32);
        }
        fn augment(
            i: usize,
            offsets: &[u32],
            edges: &[u32],
            owner: &mut [u32],
            seen: &mut [u32],
            stamp: u32,
        ) -> bool {
            for &j in &edges[offsets[i] as usize..offsets[i + 1] as usize] {
                let j = j as usize;
                if seen[j] == stamp {
                    continue;
                }
                seen[j] = stamp;
                if owner[j] == u32::MAX
                    || augment(owner[j] as usize, offsets, edges, owner, seen, stamp)
                {
                    owner[j] = i as u32;
                    return true;
                }
            }
            false
        }
        owner.clear();
        owner.resize(supplies.len(), u32::MAX);
        seen.clear();
        seen.resize(supplies.len(), 0);
        let mut groups: Vec<Deficiency> = Vec::new();
        for (i, (k, _)) in demands.iter().enumerate() {
            if !augment(i, offsets, edges, owner, seen, i as u32 + 1) {
                match groups
                    .iter_mut()
                    .find(|g| g.var == k.var && g.part == k.part)
                {
                    Some(group) => group.k += 1,
                    None => groups.push(Deficiency {
                        var: k.var,
                        part: k.part,
                        k: 1,
                    }),
                }
            }
        }
        groups.sort_by_key(|g| (g.var, g.part));
        groups
    }

    /// Coverage landmarks: each assignment of a step writes one ground
    /// instance, so conditions on different ground instances (or values)
    /// need different producer occurrences. Conditions of committed steps
    /// and goals whose instance and value are ground are grouped by
    /// instance and value; a group is served by its initial fact, or by a
    /// committed assignment that may unify with it and may precede one of
    /// its consumers, each serving at most one group. Groups a maximum
    /// matching leaves unserved need new steps writing that value part:
    /// `(var, part, k)` per part, as for [`Tokens::deficiencies`].
    /// Conditions with an unbound term, and `none` values, are left out.
    pub fn coverage(&self, ctx: &Ctx, plan: &Plan) -> Vec<Deficiency> {
        use crate::terms::{Object, Term};
        let b = &plan.bindings;
        type GroupKey = (u32, u16, Vec<Object>);
        let mut index: crate::fasthash::FastMap<GroupKey, usize> = Default::default();
        let mut groups: Vec<(GroupKey, Vec<usize>)> = Vec::new();
        let mut add = |f: &LFact, step: usize| {
            let LValue::Part { part, args } = &f.value else {
                return;
            };
            let objects: Option<Vec<Object>> = f
                .inv
                .iter()
                .chain(args)
                .map(|t| match b.resolve(*t, step) {
                    Resolved::Object(o) => Some(o),
                    Resolved::Class(_) => None,
                })
                .collect();
            let Some(objects) = objects else { return };
            let key = (f.var, *part, objects);
            match index.get(&key) {
                Some(&i) => groups[i].1.push(step),
                None => {
                    index.insert(key.clone(), groups.len());
                    groups.push((key, vec![step]));
                }
            }
        };
        for s in 1..=plan.num_steps() {
            for c in &ctx.schema_of(plan, s).conditions {
                add(c, s);
            }
        }
        for g in &ctx.task.goal {
            if g.ground() {
                add(g, GOAL_ID);
            }
        }
        // Groups their initial fact serves.
        let served_by_init = |key: &GroupKey| -> bool {
            let (var, part, objects) = key;
            ctx.init_by_var.get(var).is_some_and(|entries| {
                entries.iter().any(|(inv, value)| {
                    let n = inv.len();
                    *inv == objects[..n]
                        && matches!(value, LValue::Part { part: p, args }
                            if p == part && args.iter().map(|t| t.as_object()).eq(objects[n..].iter().copied()))
                })
            })
        };
        let open: Vec<usize> = (0..groups.len())
            .filter(|&i| !served_by_init(&groups[i].0))
            .collect();
        if open.is_empty() {
            return Vec::new();
        }
        // Supplies: committed value assignments, by step.
        let mut supplies: Vec<(usize, usize)> = Vec::new();
        for w in 1..=plan.num_steps() {
            for (a, assign) in ctx.schema_of(plan, w).assigns.iter().enumerate() {
                if matches!(assign.fact.value, LValue::Part { .. }) {
                    supplies.push((w, a));
                }
            }
        }
        let may_equal = |t: Term, step: usize, o: Object| match b.resolve(t, step) {
            Resolved::Object(x) => x == o,
            Resolved::Class(k) => b.domain(k).contains(o),
        };
        let edges: Vec<Vec<usize>> = open
            .iter()
            .map(|&g| {
                let ((var, part, objects), consumers) = &groups[g];
                supplies
                    .iter()
                    .enumerate()
                    .filter(|(_, &(w, a))| {
                        let f = &ctx.schema_of(plan, w).assigns[a].fact;
                        let LValue::Part { part: p, args } = &f.value else {
                            return false;
                        };
                        f.var == *var
                            && p == part
                            && f.inv
                                .iter()
                                .chain(args)
                                .zip(objects)
                                .all(|(t, o)| may_equal(*t, w, *o))
                            && consumers.iter().any(|&c| {
                                c != w
                                    && (c == GOAL_ID
                                        || plan.orderings.possibly_before(
                                            w,
                                            crate::orderings::StepTime::AtEnd,
                                            c,
                                            crate::orderings::StepTime::AtStart,
                                        ))
                            })
                    })
                    .map(|(j, _)| j)
                    .collect()
            })
            .collect();
        fn augment(
            i: usize,
            edges: &[Vec<usize>],
            owner: &mut [Option<usize>],
            seen: &mut [bool],
        ) -> bool {
            for &j in &edges[i] {
                if seen[j] {
                    continue;
                }
                seen[j] = true;
                if owner[j].is_none_or(|o| augment(o, edges, owner, seen)) {
                    owner[j] = Some(i);
                    return true;
                }
            }
            false
        }
        let mut owner: Vec<Option<usize>> = vec![None; supplies.len()];
        let mut out: Vec<Deficiency> = Vec::new();
        for i in 0..open.len() {
            let mut seen = vec![false; supplies.len()];
            if !augment(i, &edges, &mut owner, &mut seen) {
                let (var, part, _) = &groups[open[i]].0;
                match out.iter_mut().find(|d| d.var == *var && d.part == *part) {
                    Some(d) => d.k += 1,
                    None => out.push(Deficiency {
                        var: *var,
                        part: *part,
                        k: 1,
                    }),
                }
            }
        }
        out.sort_by_key(|d| (d.var, d.part));
        out
    }

    #[cfg(test)]
    pub(crate) fn deficiencies_reference(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        charged: &[(usize, u16)],
        strict: bool,
    ) -> Vec<Deficiency> {
        let b = &plan.bindings;
        // Demands: (key, consumer step).
        let mut demands: Vec<(Key, usize)> = Vec::new();
        for s in 1..=plan.num_steps() {
            let index = plan.bindings.steps()[s - 1] as usize;
            let schema = &ctx.task.schemas[index];
            for &(ci, ai) in &self.destroys[index] {
                let cond = &schema.conditions[ci];
                if cond.value == LValue::None
                    || charged.iter().any(|&(c, k)| c == s && k as usize == ci)
                {
                    continue;
                }
                let k = key(b, cond, s);
                // A write certainly equal to the required value ends nothing.
                if key(b, &schema.assigns[ai].fact, s) == k {
                    continue;
                }
                // One step ends one segment per ground instance: a second
                // demand of the same step counts only when its instance is
                // provably another.
                if strict
                    && demands.iter().any(|(other, step)| {
                        *step == s
                            && other.var == k.var
                            && other.part == k.part
                            && !provably_distinct(b, other, &k)
                    })
                {
                    continue;
                }
                demands.push((k, s));
            }
        }
        if demands.is_empty() {
            return Vec::new();
        }
        // Goals on a demanded variable compete for the same segments.
        for (gi, g) in ctx.task.goal.iter().enumerate() {
            // Goals are distinct ground facts (`LiftedTask::compile_goal`
            // removes repeats), so each is its own final segment. One with
            // variables has no step to resolve them in: left out.
            if !g.ground() {
                continue;
            }
            if g.value == LValue::None
                || !demands.iter().any(|(k, _)| k.var == g.var)
                || charged
                    .iter()
                    .any(|&(c, k)| c == GOAL_ID && k as usize == gi)
            {
                continue;
            }
            demands.push((key(b, g, GOAL_ID), GOAL_ID));
        }
        // Supplies: (key, producer step or 0 for the initial state).
        let mut supplies: Vec<(Key, usize)> = Vec::new();
        let vars: Vec<u32> = {
            let mut v: Vec<u32> = demands.iter().map(|(k, _)| k.var).collect();
            v.sort_unstable();
            v.dedup();
            v
        };
        for &var in &vars {
            for (inv, value) in ctx
                .init_by_var
                .get(&var)
                .map(|v| v.as_slice())
                .unwrap_or(&[])
            {
                if let LValue::Part { part, args } = value {
                    supplies.push((
                        Key {
                            var,
                            inv: inv.iter().map(|o| Resolved::Object(*o)).collect(),
                            part: *part,
                            args: args
                                .iter()
                                .map(|t| Resolved::Object(t.as_object()))
                                .collect(),
                        },
                        super::plan::INIT_ID,
                    ));
                }
            }
        }
        for s in 1..=plan.num_steps() {
            for a in &ctx.schema_of(plan, s).assigns {
                if a.fact.value != LValue::None && vars.binary_search(&a.fact.var).is_ok() {
                    supplies.push((key(b, &a.fact, s), s));
                }
            }
        }
        // Edges (supplies indexed by variable and value part), then Kuhn's
        // augmenting paths.
        // Bucketed by variable, value part and first instance object (`None`
        // when unbound or absent): a demand bound there scans its bucket and
        // the unbound one; an unbound demand scans every bucket of its value.
        type Bucket = (u32, u16, Option<crate::terms::Object>);
        let first = |k: &Key| match k.inv.first() {
            Some(Resolved::Object(o)) => Some(*o),
            _ => None,
        };
        let mut by_value: crate::fasthash::FastMap<Bucket, Vec<usize>> = Default::default();
        let mut by_part: crate::fasthash::FastMap<(u32, u16), Vec<usize>> = Default::default();
        for (j, (k, _)) in supplies.iter().enumerate() {
            by_value
                .entry((k.var, k.part, first(k)))
                .or_default()
                .push(j);
            by_part.entry((k.var, k.part)).or_default().push(j);
        }
        let empty: Vec<usize> = Vec::new();
        let edges: Vec<Vec<usize>> = demands
            .iter()
            .map(|(d, consumer)| {
                let candidates: Box<dyn Iterator<Item = usize>> = match first(d) {
                    Some(o) => Box::new(
                        by_value
                            .get(&(d.var, d.part, Some(o)))
                            .unwrap_or(&empty)
                            .iter()
                            .chain(by_value.get(&(d.var, d.part, None)).unwrap_or(&empty))
                            .copied(),
                    ),
                    None => Box::new(
                        by_part
                            .get(&(d.var, d.part))
                            .unwrap_or(&empty)
                            .iter()
                            .copied(),
                    ),
                };
                candidates
                    .filter(|&j| {
                        let (k, producer) = &supplies[j];
                        *producer != *consumer
                            && may_unify(b, d, k)
                            && (*producer == super::plan::INIT_ID
                                || plan.orderings.possibly_before(
                                    *producer,
                                    crate::orderings::StepTime::AtEnd,
                                    *consumer,
                                    crate::orderings::StepTime::AtStart,
                                ))
                    })
                    .collect()
            })
            .collect();
        let mut owner: Vec<Option<usize>> = vec![None; supplies.len()];
        fn augment(
            i: usize,
            edges: &[Vec<usize>],
            owner: &mut [Option<usize>],
            seen: &mut [bool],
        ) -> bool {
            for &j in &edges[i] {
                if seen[j] {
                    continue;
                }
                seen[j] = true;
                if owner[j].is_none_or(|o| augment(o, edges, owner, seen)) {
                    owner[j] = Some(i);
                    return true;
                }
            }
            false
        }
        let mut seen = vec![false; supplies.len()];
        let mut groups: Vec<Deficiency> = Vec::new();
        for (i, (k, _)) in demands.iter().enumerate() {
            seen.iter_mut().for_each(|x| *x = false);
            if !augment(i, &edges, &mut owner, &mut seen) {
                match groups
                    .iter_mut()
                    .find(|g| g.var == k.var && g.part == k.part)
                {
                    Some(group) => group.k += 1,
                    None => groups.push(Deficiency {
                        var: k.var,
                        part: k.part,
                        k: 1,
                    }),
                }
            }
        }
        groups.sort_by_key(|g| (g.var, g.part));
        groups
    }

    /// The implementation before `deficiencies` was factored out, kept to
    /// check that `TADD` values are unchanged.
    /// Reproduction cost of the destroyers (and goals) that no distinct
    /// supply can serve, or infinity when one has no achiever. Each needs its
    /// own segment: an initial value or a producer's write that may unify
    /// with it and may precede it. The shortfall is their number minus a
    /// maximum matching to supplies. `charged` are the open conditions ADD
    /// already prices with a new producer, as `(consumer, condition)`.
    #[cfg(test)]
    pub(crate) fn deficit_reference(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        charged: &[(usize, u16)],
    ) -> f32 {
        let b = &plan.bindings;
        // Demands: (key, consumer step).
        let mut demands: Vec<(Key, usize)> = Vec::new();
        for s in 1..=plan.num_steps() {
            let index = plan.bindings.steps()[s - 1] as usize;
            let schema = &ctx.task.schemas[index];
            for &(ci, ai) in &self.destroys[index] {
                let cond = &schema.conditions[ci];
                if cond.value == LValue::None
                    || charged.iter().any(|&(c, k)| c == s && k as usize == ci)
                {
                    continue;
                }
                let k = key(b, cond, s);
                // A write certainly equal to the required value ends nothing.
                if key(b, &schema.assigns[ai].fact, s) == k {
                    continue;
                }
                demands.push((k, s));
            }
        }
        if demands.is_empty() {
            return 0.0;
        }
        // Goals on a demanded variable compete for the same segments.
        for (gi, g) in ctx.task.goal.iter().enumerate() {
            if g.value == LValue::None
                || !demands.iter().any(|(k, _)| k.var == g.var)
                || charged
                    .iter()
                    .any(|&(c, k)| c == GOAL_ID && k as usize == gi)
            {
                continue;
            }
            demands.push((key(b, g, GOAL_ID), GOAL_ID));
        }
        // Supplies: (key, producer step or 0 for the initial state).
        let mut supplies: Vec<(Key, usize)> = Vec::new();
        let vars: Vec<u32> = {
            let mut v: Vec<u32> = demands.iter().map(|(k, _)| k.var).collect();
            v.sort_unstable();
            v.dedup();
            v
        };
        for &var in &vars {
            for (inv, value) in ctx
                .init_by_var
                .get(&var)
                .map(|v| v.as_slice())
                .unwrap_or(&[])
            {
                if let LValue::Part { part, args } = value {
                    supplies.push((
                        Key {
                            var,
                            inv: inv.iter().map(|o| Resolved::Object(*o)).collect(),
                            part: *part,
                            args: args
                                .iter()
                                .map(|t| Resolved::Object(t.as_object()))
                                .collect(),
                        },
                        super::plan::INIT_ID,
                    ));
                }
            }
        }
        for s in 1..=plan.num_steps() {
            for a in &ctx.schema_of(plan, s).assigns {
                if a.fact.value != LValue::None && vars.binary_search(&a.fact.var).is_ok() {
                    supplies.push((key(b, &a.fact, s), s));
                }
            }
        }
        // Edges (supplies indexed by variable and value part), then Kuhn's
        // augmenting paths.
        // Bucketed by variable, value part and first instance object (`None`
        // when unbound or absent): a demand bound there scans its bucket and
        // the unbound one; an unbound demand scans every bucket of its value.
        type Bucket = (u32, u16, Option<crate::terms::Object>);
        let first = |k: &Key| match k.inv.first() {
            Some(Resolved::Object(o)) => Some(*o),
            _ => None,
        };
        let mut by_value: crate::fasthash::FastMap<Bucket, Vec<usize>> = Default::default();
        let mut by_part: crate::fasthash::FastMap<(u32, u16), Vec<usize>> = Default::default();
        for (j, (k, _)) in supplies.iter().enumerate() {
            by_value
                .entry((k.var, k.part, first(k)))
                .or_default()
                .push(j);
            by_part.entry((k.var, k.part)).or_default().push(j);
        }
        let empty: Vec<usize> = Vec::new();
        let edges: Vec<Vec<usize>> = demands
            .iter()
            .map(|(d, consumer)| {
                let candidates: Box<dyn Iterator<Item = usize>> = match first(d) {
                    Some(o) => Box::new(
                        by_value
                            .get(&(d.var, d.part, Some(o)))
                            .unwrap_or(&empty)
                            .iter()
                            .chain(by_value.get(&(d.var, d.part, None)).unwrap_or(&empty))
                            .copied(),
                    ),
                    None => Box::new(
                        by_part
                            .get(&(d.var, d.part))
                            .unwrap_or(&empty)
                            .iter()
                            .copied(),
                    ),
                };
                candidates
                    .filter(|&j| {
                        let (k, producer) = &supplies[j];
                        *producer != *consumer
                            && may_unify(b, d, k)
                            && (*producer == super::plan::INIT_ID
                                || plan.orderings.possibly_before(
                                    *producer,
                                    crate::orderings::StepTime::AtEnd,
                                    *consumer,
                                    crate::orderings::StepTime::AtStart,
                                ))
                    })
                    .collect()
            })
            .collect();
        let mut owner: Vec<Option<usize>> = vec![None; supplies.len()];
        fn augment(
            i: usize,
            edges: &[Vec<usize>],
            owner: &mut [Option<usize>],
            seen: &mut [bool],
        ) -> bool {
            for &j in &edges[i] {
                if seen[j] {
                    continue;
                }
                seen[j] = true;
                if owner[j].is_none_or(|o| augment(o, edges, owner, seen)) {
                    owner[j] = Some(i);
                    return true;
                }
            }
            false
        }
        let mut total = 0.0;
        let mut seen = vec![false; supplies.len()];
        for (i, (k, _)) in demands.iter().enumerate() {
            seen.iter_mut().for_each(|x| *x = false);
            if !augment(i, &edges, &mut owner, &mut seen) {
                let cost = self
                    .repro
                    .get(&(k.var, k.part))
                    .copied()
                    .unwrap_or(f32::INFINITY);
                if !cost.is_finite() {
                    return f32::INFINITY;
                }
                total += cost;
            }
        }
        total
    }
}
