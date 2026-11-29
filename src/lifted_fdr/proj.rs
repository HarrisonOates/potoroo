//! Projection bound over committed steps (`POTOROO_LFDR_PROJ=N`, off by
//! default; at most N patterns per plan).
//!
//! A pattern is a few ground FDR variable instances. Every completion of a
//! plan, linearised, executes each committed step exactly once (as one
//! grounding its binding domains allow) and some new ground actions.
//! Projected onto the pattern, that sequence is a path in the abstract space
//! that executes each committed step's projection exactly once and pays for
//! the projected new actions. The cheapest such path costs at most the plan's
//! new steps, so it is an admissible estimate of them, and its maximum with
//! the lane's ranking is too.
//!
//! Relaxations, each of which only enlarges the set of abstract paths:
//! links, orderings, separations and codesignations between steps are
//! ignored; each committed step's variables are chosen from their current
//! domains independently of other steps; steps and new actions whose
//! projection changes no pattern value are dropped (removing a transition
//! that changes nothing from a path leaves a path); conditions outside the
//! pattern are ignored; non-ground goals are ignored. Statics are checked
//! where a grounding binds them fully (every real grounding satisfies them).
//!
//! Why: in gripper every pick reads `at-robby(rooma)` and every drop
//! `at-robby(roomb)`, so with all sixteen pick/drop steps committed, LM-cut
//! (committed effects free and reusable) and net change (prevail conditions
//! count nothing) see one move as enough. In the pattern `{at-robby,
//! free(left), free(right)}` the eight committed picks need a free gripper
//! each and two grippers serve two at a time, so the robot must return:
//! eight picks and drops need seven moves (or new drops, at the same cost).
//!
//! The bound is the cheapest-path cost by Dijkstra over (pattern values,
//! number of committed steps of each projection class executed). Steps with
//! the same projection form one class, so interchangeable balls collapse.
//! Past the state budget the least popped cost is returned (still a lower
//! bound). Results are cached by the abstract problem.

use std::cell::{Cell, RefCell};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::rc::Rc;

use super::binds::Resolved;
use super::plan::{Ctx, Plan};
use super::task::{LFact, LSchema, LValue};
use crate::fasthash::{FastMap, FastSet};
use crate::terms::{Object, Term, Variable};

/// Not applicable.
const NA: u8 = u8::MAX;
/// Most values per pattern variable (`none` included).
const MAX_VALUES: usize = 64;
/// Most variables per pattern.
const MAX_VARS: usize = 4;
/// Most groundings enumerated per schema for the new actions.
const MAX_SCHEMA_GROUNDINGS: usize = 4096;
/// Most groundings enumerated per committed step.
const MAX_STEP_GROUNDINGS: usize = 256;
/// Most abstract states (dense distance table).
const MAX_STATES: usize = 1 << 22;

thread_local! {
    /// Distance table reused across searches: (stamp, distance).
    static DIST: RefCell<(u32, Vec<(u32, u32)>)> = const { RefCell::new((0, Vec::new())) };
}

/// A ground FDR instance: variable and invariant arguments.
type Inst = (u32, Vec<Object>);
/// A ground value: `None` for `none`.
type GValue = Option<(u16, Vec<Object>)>;

/// A ground FDR fact.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct GFact {
    var: u32,
    inv: Vec<Object>,
    value: GValue,
}

/// One grounding's projection: per pattern variable and current value, the
/// next value, or [`NA`].
type Proj = Vec<Vec<u8>>;

/// The abstract space of a pattern.
struct Space {
    id: u32,
    vars: Vec<Inst>,
    /// Values per variable; value 0 is `none`.
    values: Vec<Vec<GValue>>,
    init: Vec<u8>,
    goal: Vec<Option<u8>>,
    /// New actions: projection and cost.
    actions: Vec<(Proj, u32)>,
}

impl Space {
    fn value(&self, k: usize, v: &GValue) -> Option<u8> {
        self.values[k].iter().position(|x| x == v).map(|i| i as u8)
    }

    /// The projection of a grounding (its conditions and final values), or
    /// `None` when a value is outside the domain.
    fn project(&self, conds: &[GFact], finals: &[GFact]) -> Option<Proj> {
        let mut out = Vec::with_capacity(self.vars.len());
        for (k, (var, inv)) in self.vars.iter().enumerate() {
            let n = self.values[k].len();
            let on = |f: &&GFact| f.var == *var && f.inv == *inv;
            let mut required: Option<u8> = None;
            let mut impossible = false;
            for c in conds.iter().filter(on) {
                let i = self.value(k, &c.value)?;
                if required.is_some_and(|r| r != i) {
                    impossible = true;
                }
                required = Some(i);
            }
            let next = match finals.iter().find(on) {
                Some(f) => Some(self.value(k, &f.value)?),
                None => None,
            };
            let mut table = vec![NA; n];
            if !impossible {
                for (v, slot) in table.iter_mut().enumerate() {
                    if required.is_none_or(|r| r as usize == v) {
                        *slot = next.unwrap_or(v as u8);
                    }
                }
            }
            out.push(table);
        }
        Some(out)
    }
}

fn identity(p: &Proj) -> bool {
    p.iter().all(|t| {
        t.iter()
            .enumerate()
            .all(|(v, &n)| n == NA || n as usize == v)
    })
}

pub struct Projection {
    spaces: RefCell<HashMap<Vec<Inst>, Option<Rc<Space>>>>,
    cache: RefCell<FastMap<Vec<u8>, u32>>,
    patterns: usize,
    budget: usize,
    pub evaluations: Cell<usize>,
    pub raised: Cell<usize>,
    /// The search's sampling window (evaluations, raised), the generated
    /// count until which the bound is paused, and the number of pauses.
    pub window: Cell<(usize, usize)>,
    pub paused_until: Cell<usize>,
    pub pauses: Cell<usize>,
    /// Consecutive failed windows.
    pub failed: Cell<u32>,
    pub hits: Cell<usize>,
    pub searches: Cell<usize>,
    pub time: Cell<std::time::Duration>,
}

impl Projection {
    pub fn new(patterns: usize) -> Self {
        Projection {
            spaces: Default::default(),
            cache: Default::default(),
            patterns,
            budget: std::env::var("POTOROO_LFDR_PROJ_BUDGET")
                .ok()
                .and_then(|v| v.parse().ok())
                .unwrap_or(20_000),
            evaluations: Cell::new(0),
            raised: Cell::new(0),
            window: Cell::new((0, 0)),
            paused_until: Cell::new(0),
            pauses: Cell::new(0),
            failed: Cell::new(0),
            hits: Cell::new(0),
            searches: Cell::new(0),
            time: Cell::new(Default::default()),
        }
    }

    /// Grounds a fact under `term_of`; `None` if a term is unbound.
    fn ground(fact: &LFact, term_of: &impl Fn(Term) -> Option<Object>) -> Option<GFact> {
        let inv = fact
            .inv
            .iter()
            .map(|t| term_of(*t))
            .collect::<Option<Vec<_>>>()?;
        let value = match &fact.value {
            LValue::None => None,
            LValue::Part { part, args } => Some((
                *part,
                args.iter()
                    .map(|t| term_of(*t))
                    .collect::<Option<Vec<_>>>()?,
            )),
        };
        Some(GFact {
            var: fact.var,
            inv,
            value,
        })
    }

    /// Ground conditions and final instance values of one grounding of the
    /// facts given.
    fn variant(
        conds: &[&LFact],
        assigns: &[&LFact],
        term_of: &impl Fn(Term) -> Option<Object>,
    ) -> Option<(Vec<GFact>, Vec<GFact>)> {
        let conds = conds
            .iter()
            .map(|f| Self::ground(f, term_of))
            .collect::<Option<Vec<_>>>()?;
        // `none` assignments take effect first; a value assignment to the
        // same instance wins.
        let mut finals: Vec<GFact> = Vec::new();
        for f in assigns {
            let g = Self::ground(f, term_of)?;
            match finals.iter_mut().find(|h| h.var == g.var && h.inv == g.inv) {
                Some(h) => {
                    if g.value.is_some() {
                        *h = g;
                    }
                }
                None => finals.push(g),
            }
        }
        Some((conds, finals))
    }

    /// Whether a grounding satisfies the schema's statics and
    /// (in)equalities that `term_of` binds fully.
    fn statics_hold(
        ctx: &Ctx,
        schema: &LSchema,
        term_of: &impl Fn(Term) -> Option<Object>,
    ) -> bool {
        let ground_atom = |a: &crate::formula::Atom| {
            a.terms
                .iter()
                .map(|t| term_of(*t).map(Term::Object))
                .collect::<Option<Vec<_>>>()
                .map(|terms| crate::formula::Atom {
                    predicate: a.predicate,
                    terms,
                })
        };
        let pair = |(l, r): &(Term, Term)| match (term_of(*l), term_of(*r)) {
            (Some(a), Some(b)) => Some(a == b),
            _ => None,
        };
        schema
            .statics
            .iter()
            .all(|a| ground_atom(a).is_none_or(|g| ctx.statics.contains(&g)))
            && schema
                .negated_statics
                .iter()
                .all(|a| ground_atom(a).is_none_or(|g| !ctx.statics.contains(&g)))
            && schema.equalities.iter().all(|e| pair(e) != Some(false))
            && schema.inequalities.iter().all(|e| pair(e) != Some(true))
    }

    /// A schema's facts on the pattern's variables.
    fn relevant<'s>(schema: &'s LSchema, vars: &[Inst]) -> (Vec<&'s LFact>, Vec<&'s LFact>) {
        let rel = |f: &LFact| vars.iter().any(|(v, _)| *v == f.var);
        let conds = schema.conditions.iter().filter(|f| rel(f)).collect();
        let assigns = schema
            .assigns
            .iter()
            .map(|a| &a.fact)
            .filter(|f| rel(f))
            .collect();
        (conds, assigns)
    }

    fn terms(f: &LFact) -> impl Iterator<Item = Term> + '_ {
        let args: &[Term] = match &f.value {
            LValue::None => &[],
            LValue::Part { args, .. } => args,
        };
        f.inv.iter().chain(args).copied()
    }

    /// Builds the abstract space of a pattern, or `None` when too large.
    fn build_space(ctx: &Ctx, vars: &[Inst], id: u32) -> Option<Space> {
        // Ground every schema over the variables of its relevant facts.
        let mut groundings: Vec<(Vec<GFact>, Vec<GFact>, u32)> = Vec::new();
        for schema in &ctx.task.schemas {
            let (conds, assigns) = Self::relevant(schema, vars);
            if assigns.is_empty() {
                // It changes nothing in the pattern.
                continue;
            }
            let mut params: Vec<Variable> = Vec::new();
            for f in conds.iter().chain(&assigns) {
                for t in Self::terms(f) {
                    if let Term::Variable(v) = t {
                        if !params.contains(&v) {
                            params.push(v);
                        }
                    }
                }
            }
            // Domains, narrowed by unary statics.
            let mut domains: Vec<Vec<Object>> = Vec::new();
            for &v in &params {
                let mut dom: Vec<Object> = ctx.type_set(v).iter().collect();
                for a in &schema.statics {
                    let unbound: Vec<usize> = (0..a.terms.len())
                        .filter(|&i| matches!(a.terms[i], Term::Variable(_)))
                        .collect();
                    if unbound.len() == 1 && a.terms[unbound[0]] == Term::Variable(v) {
                        dom.retain(|&o| {
                            let mut terms = a.terms.clone();
                            terms[unbound[0]] = Term::Object(o);
                            ctx.statics.contains(&crate::formula::Atom {
                                predicate: a.predicate,
                                terms,
                            })
                        });
                    }
                }
                domains.push(dom);
            }
            let total = domains
                .iter()
                .try_fold(1usize, |acc, d| acc.checked_mul(d.len()))?;
            if total > MAX_SCHEMA_GROUNDINGS {
                return None;
            }
            let mut choice = vec![0usize; params.len()];
            for _ in 0..total {
                let term_of = |t: Term| match t {
                    Term::Object(o) => Some(o),
                    Term::Variable(v) => params
                        .iter()
                        .position(|p| *p == v)
                        .map(|i| domains[i][choice[i]]),
                };
                if Self::statics_hold(ctx, schema, &term_of) {
                    if let Some((c, f)) = Self::variant(&conds, &assigns, &term_of) {
                        groundings.push((c, f, schema.cost as u32));
                    }
                }
                for i in 0..choice.len() {
                    choice[i] += 1;
                    if choice[i] < domains[i].len() {
                        break;
                    }
                    choice[i] = 0;
                }
            }
        }
        // Value domains: `none`, the initial value, goal values and every
        // value a grounding requires or assigns.
        let mut values: Vec<Vec<GValue>> = vars.iter().map(|_| vec![None]).collect();
        let mut init = vec![0u8; vars.len()];
        let mut goal = vec![None; vars.len()];
        let goal_facts: Vec<GFact> = ctx
            .task
            .goal
            .iter()
            .filter_map(|f| {
                Self::ground(f, &|t: Term| match t {
                    Term::Object(o) => Some(o),
                    Term::Variable(_) => None,
                })
            })
            .collect();
        for (k, (var, inv)) in vars.iter().enumerate() {
            let add = |v: &GValue, values: &mut Vec<Vec<GValue>>| -> Option<u8> {
                if let Some(i) = values[k].iter().position(|x| x == v) {
                    return Some(i as u8);
                }
                if values[k].len() >= MAX_VALUES {
                    return None;
                }
                values[k].push(v.clone());
                Some((values[k].len() - 1) as u8)
            };
            if let Some(LValue::Part { part, args }) = ctx.task.init.get(&(*var, inv.clone())) {
                let v = Some((*part, args.iter().map(|t| t.as_object()).collect()));
                init[k] = add(&v, &mut values)?;
            }
            for f in goal_facts.iter().filter(|f| f.var == *var && f.inv == *inv) {
                goal[k] = Some(add(&f.value, &mut values)?);
            }
            for (c, f, _) in &groundings {
                for g in c.iter().chain(f).filter(|g| g.var == *var && g.inv == *inv) {
                    add(&g.value, &mut values)?;
                }
            }
        }
        let mut space = Space {
            id,
            vars: vars.to_vec(),
            values,
            init,
            goal,
            actions: Vec::new(),
        };
        let mut seen: FastSet<(Proj, u32)> = Default::default();
        for (conds, finals, cost) in &groundings {
            let p = space.project(conds, finals)?;
            if identity(&p) {
                continue;
            }
            if seen.insert((p.clone(), *cost)) {
                space.actions.push((p, *cost));
            }
        }
        Some(space)
    }

    fn space(&self, ctx: &Ctx, vars: &[Inst]) -> Option<Rc<Space>> {
        if let Some(s) = self.spaces.borrow().get(vars) {
            return s.clone();
        }
        let id = self.spaces.borrow().len() as u32;
        let space = Self::build_space(ctx, vars, id).map(Rc::new);
        if std::env::var_os("POTOROO_LFDR_PROJ_DEBUG").is_some() {
            eprintln!(
                "proj space {id} {:?}: {}",
                vars,
                space.as_ref().map_or("too large".to_string(), |s| format!(
                    "values {:?}, {} actions",
                    s.values.iter().map(|v| v.len()).collect::<Vec<_>>(),
                    s.actions.len()
                ))
            );
        }
        self.spaces
            .borrow_mut()
            .insert(vars.to_vec(), space.clone());
        space
    }

    /// The ground instances a fact of step `s` may be on (at most `limit`).
    fn possible_instances(plan: &Plan, s: usize, f: &LFact, limit: usize, out: &mut Vec<Inst>) {
        let b = &plan.bindings;
        let cands: Vec<Vec<Object>> = f
            .inv
            .iter()
            .map(|t| match b.resolve(*t, s) {
                Resolved::Object(o) => vec![o],
                Resolved::Class(c) => b.domain(c).iter().collect(),
            })
            .collect();
        let total = cands.iter().map(|c| c.len()).product::<usize>();
        if total == 0 || total > limit {
            return;
        }
        let mut choice = vec![0usize; cands.len()];
        for _ in 0..total {
            out.push((
                f.var,
                cands.iter().zip(&choice).map(|(c, &i)| c[i]).collect(),
            ));
            for i in 0..choice.len() {
                choice[i] += 1;
                if choice[i] < cands[i].len() {
                    break;
                }
                choice[i] = 0;
            }
        }
    }

    /// Patterns for a plan: a *contested* instance, which committed steps
    /// read at two or more values, with the instances that committed
    /// readers of it consume (read and write), most consumers first.
    fn patterns(&self, ctx: &Ctx, plan: &Plan) -> Vec<Vec<Inst>> {
        let b = &plan.bindings;
        let mut readers: FastMap<Inst, (Vec<GValue>, usize)> = Default::default();
        for s in 1..=plan.num_steps() {
            let schema = ctx.schema_of(plan, s);
            let term_of = |t: Term| match b.resolve(t, s) {
                Resolved::Object(o) => Some(o),
                Resolved::Class(_) => None,
            };
            for c in &schema.conditions {
                if let Some(g) = Self::ground(c, &term_of) {
                    let e = readers.entry((g.var, g.inv)).or_default();
                    if !e.0.contains(&g.value) {
                        e.0.push(g.value);
                    }
                    e.1 += 1;
                }
            }
        }
        let mut ys: Vec<(&Inst, usize)> = readers
            .iter()
            .filter(|(_, (vals, _))| vals.len() >= 2)
            .map(|(i, (_, n))| (i, *n))
            .collect();
        ys.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        let mut out = Vec::new();
        let mut insts = Vec::new();
        for &(y, _) in ys.iter().take(self.patterns) {
            // Instances consumed by committed readers of `y`.
            // Each consumer counts 1/n towards each of the n instances it
            // may consume.
            let mut consumed: FastMap<Inst, f64> = Default::default();
            for s in 1..=plan.num_steps() {
                let schema = ctx.schema_of(plan, s);
                let reads_y = schema.conditions.iter().any(|c| {
                    c.var == y.0
                        && c.inv.len() == y.1.len()
                        && c.inv.iter().zip(&y.1).all(|(t, o)| match b.resolve(*t, s) {
                            Resolved::Object(x) => x == *o,
                            Resolved::Class(k) => b.domain(k).contains(*o),
                        })
                });
                if !reads_y {
                    continue;
                }
                for a in &schema.assigns {
                    let Some(pre) = a.pre else { continue };
                    insts.clear();
                    Self::possible_instances(plan, s, &schema.conditions[pre], 64, &mut insts);
                    let share = 1.0 / insts.len().max(1) as f64;
                    for i in insts.drain(..) {
                        if i != *y {
                            *consumed.entry(i).or_default() += share;
                        }
                    }
                }
            }
            let mut xs: Vec<(Inst, f64)> = consumed
                .into_iter()
                .filter(|(_, n)| *n >= 2.0 - 1e-9)
                .collect();
            xs.sort_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
            let Some(&((top_var, _), top)) = xs.first() else {
                continue;
            };
            // A family of instances of one variable (a resource such as
            // grippers), the most consumed only (at least half the top).
            xs.retain(|((var, _), n)| *var == top_var && 2.0 * n >= top - 1e-9);
            let mut vars = vec![y.clone()];
            vars.extend(xs.into_iter().take(MAX_VARS - 1).map(|(i, _)| i));
            out.push(vars);
        }
        out
    }

    /// Committed steps' projection classes: (count, groundings), sorted;
    /// `None` when a step has too many groundings.
    fn classes(ctx: &Ctx, plan: &Plan, space: &Space) -> Option<Vec<(u32, Vec<Proj>)>> {
        let b = &plan.bindings;
        let mut classes: FastMap<Vec<Proj>, u32> = Default::default();
        for s in 1..=plan.num_steps() {
            let schema = ctx.schema_of(plan, s);
            let (conds, assigns) = Self::relevant(schema, &space.vars);
            if conds.is_empty() && assigns.is_empty() {
                continue;
            }
            let mut free: Vec<super::binds::ClassId> = Vec::new();
            for f in conds.iter().chain(&assigns) {
                for t in Self::terms(f) {
                    if let Resolved::Class(c) = b.resolve(t, s) {
                        if !free.contains(&c) {
                            free.push(c);
                        }
                    }
                }
            }
            let domains: Vec<Vec<Object>> =
                free.iter().map(|&c| b.domain(c).iter().collect()).collect();
            let total = domains
                .iter()
                .try_fold(1usize, |acc, d| acc.checked_mul(d.len()))?;
            if total > MAX_STEP_GROUNDINGS {
                return None;
            }
            let mut choice = vec![0usize; free.len()];
            let mut variants: Vec<Proj> = Vec::new();
            for _ in 0..total {
                let term_of = |t: Term| match b.resolve(t, s) {
                    Resolved::Object(o) => Some(o),
                    Resolved::Class(c) => free
                        .iter()
                        .position(|k| *k == c)
                        .map(|i| domains[i][choice[i]]),
                };
                if Self::statics_hold(ctx, schema, &term_of) {
                    let (gc, gf) = Self::variant(&conds, &assigns, &term_of)?;
                    variants.push(space.project(&gc, &gf)?);
                }
                for i in 0..choice.len() {
                    choice[i] += 1;
                    if choice[i] < domains[i].len() {
                        break;
                    }
                    choice[i] = 0;
                }
            }
            variants.sort();
            variants.dedup();
            // A step whose every grounding changes no pattern value is
            // dropped: it can run wherever it is applicable.
            if !variants.is_empty() && variants.iter().all(identity) {
                continue;
            }
            *classes.entry(variants).or_default() += 1;
        }
        let mut out: Vec<(u32, Vec<Proj>)> = classes.into_iter().map(|(v, n)| (n, v)).collect();
        out.sort();
        Some(out)
    }

    /// Cheapest abstract path, `u32::MAX` when there is none, or `None`
    /// when the space has more than [`MAX_STATES`] states. States are
    /// indexed densely (mixed radix: values, then executed counts); 0-1
    /// breadth-first search when every cost is 0 or 1, Dijkstra otherwise.
    fn search(&self, space: &Space, classes: &[(u32, Vec<Proj>)]) -> Option<u32> {
        let nv = space.vars.len();
        let mut radix: Vec<usize> = space.values.iter().map(|v| v.len()).collect();
        radix.extend(classes.iter().map(|(n, _)| *n as usize + 1));
        let mut strides = Vec::with_capacity(radix.len());
        let mut total = 1usize;
        for &r in &radix {
            strides.push(total);
            total = total.checked_mul(r)?;
            if total > MAX_STATES {
                return None;
            }
        }
        let start: usize = space
            .init
            .iter()
            .enumerate()
            .map(|(k, &v)| v as usize * strides[k])
            .sum();
        let full: usize = classes
            .iter()
            .enumerate()
            .map(|(i, (n, _))| *n as usize * strides[nv + i])
            .sum();
        let unit = space.actions.iter().all(|(_, c)| *c <= 1);
        DIST.with(|cell| {
            let mut buf = cell.borrow_mut();
            let (stamp, dist) = &mut *buf;
            *stamp = stamp.wrapping_add(1);
            if *stamp == 0 {
                dist.iter_mut().for_each(|d| *d = (0, 0));
                *stamp = 1;
            }
            let stamp = *stamp;
            if dist.len() < total {
                dist.resize(total, (0, 0));
            }
            let get = |dist: &Vec<(u32, u32)>, i: usize| {
                if dist[i].0 == stamp {
                    dist[i].1
                } else {
                    u32::MAX
                }
            };
            let mut deque: std::collections::VecDeque<(u32, usize)> = Default::default();
            let mut heap: BinaryHeap<Reverse<(u32, usize)>> = BinaryHeap::new();
            dist[start] = (stamp, 0);
            if unit {
                deque.push_back((0, start));
            } else {
                heap.push(Reverse((0, start)));
            }
            let mut vals = vec![0usize; nv];
            let mut popped = 0usize;
            loop {
                let (g, s) = if unit {
                    match deque.pop_front() {
                        Some(x) => x,
                        None => break,
                    }
                } else {
                    match heap.pop() {
                        Some(Reverse(x)) => x,
                        None => break,
                    }
                };
                if get(dist, s) < g {
                    continue;
                }
                let mut counts_part = s;
                for k in 0..nv {
                    vals[k] = (s / strides[k]) % radix[k];
                    counts_part -= vals[k] * strides[k];
                }
                if counts_part == full
                    && space
                        .goal
                        .iter()
                        .zip(&vals)
                        .all(|(g, &v)| g.is_none_or(|g| g as usize == v))
                {
                    return Some(g);
                }
                popped += 1;
                if popped > self.budget {
                    return Some(g);
                }
                let mut relax = |p: &Proj, bump: usize, cost: u32, dist: &mut Vec<(u32, u32)>| {
                    let mut next = counts_part + bump;
                    for k in 0..nv {
                        let n = p[k][vals[k]];
                        if n == NA {
                            return;
                        }
                        next += n as usize * strides[k];
                    }
                    let ng = g + cost;
                    if ng < get(dist, next) {
                        dist[next] = (stamp, ng);
                        if !unit {
                            heap.push(Reverse((ng, next)));
                        } else if cost == 0 {
                            deque.push_front((ng, next));
                        } else {
                            deque.push_back((ng, next));
                        }
                    }
                };
                for (i, (n, variants)) in classes.iter().enumerate() {
                    let done = (s / strides[nv + i]) % radix[nv + i];
                    if done >= *n as usize {
                        continue;
                    }
                    for p in variants {
                        relax(p, strides[nv + i], 0, dist);
                    }
                }
                for (p, cost) in &space.actions {
                    relax(p, 0, *cost, dist);
                }
            }
            Some(u32::MAX)
        })
    }

    /// A lower bound on the cost of the new steps of any completion of
    /// `plan`.
    pub fn bound(&self, ctx: &Ctx, plan: &Plan) -> f32 {
        let started = std::time::Instant::now();
        self.evaluations.set(self.evaluations.get() + 1);
        let mut best = 0u32;
        for vars in self.patterns(ctx, plan) {
            let Some(space) = self.space(ctx, &vars) else {
                continue;
            };
            let Some(classes) = Self::classes(ctx, plan, &space) else {
                continue;
            };
            let mut key: Vec<u8> = space.id.to_le_bytes().to_vec();
            for (n, variants) in &classes {
                key.extend_from_slice(&n.to_le_bytes());
                key.push(variants.len() as u8);
                for p in variants {
                    for t in p {
                        key.extend_from_slice(t);
                    }
                }
            }
            let cached = self.cache.borrow().get(&key).copied();
            let value = match cached {
                Some(v) => {
                    self.hits.set(self.hits.get() + 1);
                    v
                }
                None => {
                    self.searches.set(self.searches.get() + 1);
                    let Some(v) = self.search(&space, &classes) else {
                        continue;
                    };
                    self.cache.borrow_mut().insert(key, v);
                    v
                }
            };
            if trace_steps().is_some_and(|n| plan.num_steps() >= n) {
                eprintln!(
                    "proj trace: steps={} cost={} space={} classes={:?} value={}",
                    plan.num_steps(),
                    plan.cost,
                    space.id,
                    classes
                        .iter()
                        .map(|(n, v)| (*n, v.len()))
                        .collect::<Vec<_>>(),
                    value
                );
                if std::env::var_os("POTOROO_LFDR_PROJ_TRACE_FULL").is_some() {
                    eprintln!(
                        "   vars {:?} values {:?} init {:?} goal {:?}",
                        space.vars, space.values, space.init, space.goal
                    );
                    for s in 1..=plan.num_steps() {
                        let schema = ctx.schema_of(plan, s);
                        let args: Vec<String> = schema
                            .parameters
                            .iter()
                            .map(|v| match plan.bindings.resolve(Term::Variable(*v), s) {
                                Resolved::Object(o) => format!("{}", o.0),
                                Resolved::Class(k) => format!(
                                    "c{:?}",
                                    plan.bindings
                                        .domain(k)
                                        .iter()
                                        .map(|o| o.0)
                                        .collect::<Vec<_>>()
                                ),
                            })
                            .collect();
                        eprintln!("   step {s}: {}({})", schema.name, args.join(" "));
                    }
                    for (n, variants) in &classes {
                        eprintln!("   x{n}: {:?}", variants);
                    }
                    for (p, c) in &space.actions {
                        eprintln!("   action c{c}: {:?}", p);
                    }
                }
            }
            best = best.max(value);
        }
        self.time.set(self.time.get() + started.elapsed());
        if best == u32::MAX {
            f32::INFINITY
        } else {
            best as f32
        }
    }
}

/// `POTOROO_LFDR_PROJ_TRACE=N`: print the classes and value for plans of at
/// least N steps.
fn trace_steps() -> Option<usize> {
    static N: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("POTOROO_LFDR_PROJ_TRACE")
            .ok()
            .and_then(|v| v.parse().ok())
    })
}

/// Instance-change deficit (`POTOROO_LFDR_DEFICIT=1`, off by default).
///
/// For a variable `V` that no schema assigns twice (so a new step writes at
/// most one instance of `V`), every goal instance `I` of `V` must be written
/// at least `d(I)` times between the initial state and the goal (`d` is the
/// fewest writes from its initial to its goal value, by search in `I`'s own
/// projection). Committed writes of `V` are grouped by their resolved
/// instance (objects, or binding classes): the writes of one group all land
/// on one instance, whatever its classes bind to, so a group can supply at
/// most `min(writes, max d over the instances it may be)` of the needed
/// writes. The writes no group can supply (`sum d` minus a maximum flow from
/// groups to instances, which relaxes the one-instance-per-group condition)
/// are new steps, each costing at least `V`'s cheapest writer.
///
/// Why: plateau plans in gripper reuse one unbound ball class through many
/// pick/drop steps (a chain of `free(g)` suppliers). In the delete
/// relaxation those committed effects are free and unbound, so they achieve
/// every `at(ball, roomb)` goal at once; here they count once.
#[allow(clippy::type_complexity)]
pub struct Deficit {
    /// Per variable: goal instances with their `d`, and the cheapest writer.
    vars: Vec<(u32, Vec<(Vec<Object>, u32)>, u32)>,
    pub raised: Cell<usize>,
    pub time: Cell<std::time::Duration>,
}

impl Deficit {
    pub fn new(ctx: &Ctx) -> Self {
        let task = ctx.task;
        let helper = Projection::new(1);
        let mut vars = Vec::new();
        for v in 0..task.vars.len() as u32 {
            let once = task
                .schemas
                .iter()
                .all(|s| s.assigns.iter().filter(|a| a.fact.var == v).count() <= 1);
            let Some(cheapest) = task
                .schemas
                .iter()
                .filter(|s| s.assigns.iter().any(|a| a.fact.var == v))
                .map(|s| s.cost as u32)
                .min()
            else {
                continue;
            };
            if !once || cheapest == 0 {
                continue;
            }
            let mut insts = Vec::new();
            for f in &task.goal {
                if f.var != v {
                    continue;
                }
                let Some(g) = Projection::ground(f, &|t: Term| match t {
                    Term::Object(o) => Some(o),
                    Term::Variable(_) => None,
                }) else {
                    continue;
                };
                let init = task
                    .init
                    .get(&(v, g.inv.clone()))
                    .cloned()
                    .unwrap_or(LValue::None);
                let init: GValue = match init {
                    LValue::None => None,
                    LValue::Part { part, args } => {
                        Some((part, args.iter().map(|t| t.as_object()).collect()))
                    }
                };
                if init == g.value {
                    continue;
                }
                // Fewest writes, by unit-cost search in the instance's own
                // projection (one write at least when it is too large).
                let d = Projection::build_space(ctx, &[(v, g.inv.clone())], u32::MAX)
                    .and_then(|mut space| {
                        space.actions.iter_mut().for_each(|(_, c)| *c = 1);
                        helper.search(&space, &[])
                    })
                    .unwrap_or(1)
                    .max(1);
                if d == u32::MAX {
                    // Unreachable goal: leave it to the other bounds.
                    continue;
                }
                insts.push((g.inv, d));
            }
            if !insts.is_empty() {
                if std::env::var_os("POTOROO_LFDR_PROJ_DEBUG").is_some() {
                    eprintln!(
                        "deficit var {v}: {} goal instances, d {:?}, writer cost {cheapest}",
                        insts.len(),
                        insts.iter().map(|(_, d)| *d).collect::<Vec<_>>()
                    );
                }
                vars.push((v, insts, cheapest));
            }
        }
        Deficit {
            vars,
            raised: Cell::new(0),
            time: Cell::new(Default::default()),
        }
    }

    pub fn bound(&self, ctx: &Ctx, plan: &Plan) -> f32 {
        let started = std::time::Instant::now();
        let b = &plan.bindings;
        let mut best = 0u32;
        for (v, insts, cheapest) in &self.vars {
            // Committed writes of `v`, grouped by resolved instance.
            let mut groups: Vec<(Vec<Resolved>, u32, usize)> = Vec::new();
            for s in 1..=plan.num_steps() {
                let schema = ctx.schema_of(plan, s);
                for a in schema.assigns.iter().filter(|a| a.fact.var == *v) {
                    let key: Vec<Resolved> = a
                        .fact
                        .inv
                        .iter()
                        .map(|t| match b.resolve(*t, s) {
                            Resolved::Class(c) => Resolved::Class(b.representative(c)),
                            r => r,
                        })
                        .collect();
                    match groups.iter_mut().find(|(k, _, _)| *k == key) {
                        Some(g) => g.1 += 1,
                        None => groups.push((key, 1, s)),
                    }
                }
            }
            let need: u32 = insts.iter().map(|(_, d)| *d).sum();
            // Edges: group -> instances it may be.
            let compatible = |key: &[Resolved], inv: &[Object]| {
                key.iter().zip(inv).all(|(r, o)| match r {
                    Resolved::Object(x) => x == o,
                    Resolved::Class(c) => b.domain(*c).contains(*o),
                })
            };
            let mut supply: Vec<u32> = Vec::with_capacity(groups.len());
            let mut adj: Vec<Vec<usize>> = Vec::with_capacity(groups.len());
            for (key, w, _) in &groups {
                let edges: Vec<usize> = (0..insts.len())
                    .filter(|&i| compatible(key, &insts[i].0))
                    .collect();
                let cap = edges.iter().map(|&i| insts[i].1).max().unwrap_or(0);
                supply.push((*w).min(cap));
                adj.push(edges);
            }
            let flow = max_flow(
                &supply,
                &adj,
                &insts.iter().map(|(_, d)| *d).collect::<Vec<_>>(),
            );
            best = best.max((need - flow) * cheapest);
        }
        self.time.set(self.time.get() + started.elapsed());
        best as f32
    }
}

/// Maximum flow from groups (capacities `supply`) through `adj` to
/// instances (capacities `demand`), by augmenting paths.
pub(crate) fn max_flow(supply: &[u32], adj: &[Vec<usize>], demand: &[u32]) -> u32 {
    let (ng, ni) = (supply.len(), demand.len());
    // flow[g][k]: flow on the k-th edge of group g.
    let mut flow: Vec<Vec<u32>> = adj.iter().map(|e| vec![0; e.len()]).collect();
    let mut out = vec![0u32; ng];
    let mut into = vec![0u32; ni];
    let mut total = 0;
    loop {
        // BFS over groups and instances in the residual graph.
        let mut prev_g: Vec<Option<(usize, usize)>> = vec![None; ng]; // reached via instance i, edge k (backward)
        let mut prev_i: Vec<Option<(usize, usize)>> = vec![None; ni]; // reached via group g, edge k (forward)
        let mut seen_g = vec![false; ng];
        let mut seen_i = vec![false; ni];
        let mut queue: std::collections::VecDeque<(bool, usize)> = Default::default();
        for g in 0..ng {
            if out[g] < supply[g] {
                seen_g[g] = true;
                queue.push_back((true, g));
            }
        }
        let mut end = None;
        while let Some((is_g, x)) = queue.pop_front() {
            if is_g {
                for (k, &i) in adj[x].iter().enumerate() {
                    if !seen_i[i] {
                        seen_i[i] = true;
                        prev_i[i] = Some((x, k));
                        if into[i] < demand[i] {
                            end = Some(i);
                            break;
                        }
                        queue.push_back((false, i));
                    }
                }
                if end.is_some() {
                    break;
                }
            } else {
                // Backward along edges carrying flow into instance x.
                for g in 0..ng {
                    if seen_g[g] {
                        continue;
                    }
                    if let Some(k) = adj[g].iter().position(|&i| i == x) {
                        if flow[g][k] > 0 {
                            seen_g[g] = true;
                            prev_g[g] = Some((x, k));
                            queue.push_back((true, g));
                        }
                    }
                }
            }
        }
        let Some(mut i) = end else { break };
        // Augment by one unit along the path.
        into[i] += 1;
        loop {
            let (g, k) = prev_i[i].expect("on the path");
            flow[g][k] += 1;
            match prev_g[g] {
                None => {
                    out[g] += 1;
                    break;
                }
                Some((i2, k2)) => {
                    flow[g][k2] -= 1;
                    i = i2;
                }
            }
        }
        total += 1;
    }
    total
}

/// Whether some committed step of positive cost is certainly a no-op: each
/// of its assignments rewrites the value its own condition on that instance
/// requires (e.g. `move(rooma, rooma)`, or `move(?x, ?x)` with both
/// arguments in one binding class). Removing such a step from any
/// linearised completion leaves a valid plan that is cheaper, so no
/// completion of the plan is optimal (`POTOROO_LFDR_NOOP=1`).
pub fn has_noop_step(ctx: &Ctx, plan: &Plan) -> bool {
    let b = &plan.bindings;
    (1..=plan.num_steps()).any(|s| {
        let schema = ctx.schema_of(plan, s);
        schema.cost > 0
            && !schema.assigns.is_empty()
            && schema.assigns.iter().all(|a| {
                let Some(c) = a.pre else { return false };
                let cond = &schema.conditions[c];
                let eq = |l: &Term, r: &Term| b.terms_equal(*l, s, *r, s);
                cond.inv.len() == a.fact.inv.len()
                    && cond.inv.iter().zip(&a.fact.inv).all(|(l, r)| eq(l, r))
                    && match (&cond.value, &a.fact.value) {
                        (LValue::None, LValue::None) => true,
                        (LValue::Part { part: p, args: x }, LValue::Part { part: q, args: y }) => {
                            p == q && x.len() == y.len() && x.iter().zip(y).all(|(l, r)| eq(l, r))
                        }
                        _ => false,
                    }
            })
    })
}
