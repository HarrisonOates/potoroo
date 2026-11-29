//! `OCLP`: the optimal cost partition of the landmarks `TLMCUT` uses, as a
//! linear program over operator counts.
//!
//! Variables count the steps a solution adds: one per ground action that
//! occurs in a cut, and one per schema for its other ground actions (they
//! are interchangeable: same cost, same token coefficients, in no cut).
//! Constraints are the LM-cut cuts, `Σ_{o∈L} Y_o >= 1`, and the token
//! landmarks, `Σ_o a_o·Y_o >= k`. The counts of any solution's added steps
//! satisfy all of them, so the optimum is a lower bound on their cost, and
//! every cost partition over these landmarks (both terms of `TLMCUT`) is a
//! feasible dual, so `TLMCUT <= OCLP` (`docs/lifted-fdr-tlmcut.md`, L5).
//!
//! Slow (a simplex solve per node); it exists to test `TLMCUT` and to
//! measure what its greedy partition gives away.

use good_lp::solvers::microlp::microlp;
use good_lp::{constraint, variable, Expression, ProblemVariables, Solution, SolverModel};

use crate::fasthash::FastMap;
use crate::lmcut::Cut;

use super::relaxed::Relaxed;
use super::token::{Deficiency, Tokens};

/// Minimises `Σ costs[v]·x_v` over `x >= 0` subject to
/// `Σ coefficient·x_v >= bound` per constraint. `None`: infeasible.
pub fn landmark_lp(costs: &[f64], constraints: &[(Vec<(usize, f64)>, f64)]) -> Option<f64> {
    if constraints
        .iter()
        .any(|(terms, bound)| terms.is_empty() && *bound > 0.0)
    {
        return None;
    }
    if constraints.is_empty() {
        return Some(0.0);
    }
    let mut problem = ProblemVariables::new();
    let vars: Vec<_> = costs
        .iter()
        .map(|_| problem.add(variable().min(0.0)))
        .collect();
    let objective: Expression = vars.iter().zip(costs).map(|(v, c)| *c * *v).sum();
    let mut model = problem.minimise(objective.clone()).using(microlp);
    for (terms, bound) in constraints {
        let lhs: Expression = terms.iter().map(|(v, a)| *a * vars[*v]).sum();
        model = model.with(constraint!(lhs >= *bound));
    }
    let solution = model.solve().ok()?;
    Some(solution.eval(&objective))
}

/// The LP bound (scaled) for the given cuts and token landmarks. `None`: a
/// token landmark has no reachable producer (which [`super::tlmcut::bounds`]
/// rules out before calling this), or the solver failed.
pub(crate) fn oclp(
    relaxed: &Relaxed,
    tokens: &Tokens,
    cuts: &[Cut],
    groups: &[Deficiency],
) -> Option<f64> {
    let mut costs: Vec<f64> = Vec::new();
    let mut action_var: FastMap<usize, usize> = Default::default();
    let mut schema_var: FastMap<u32, usize> = Default::default();
    let mut constraints: Vec<(Vec<(usize, f64)>, f64)> = Vec::new();
    for cut in cuts {
        let terms = cut
            .operators
            .iter()
            .map(|&action| {
                let var = *action_var.entry(action).or_insert_with(|| {
                    costs.push(f64::from(relaxed.costs[action]));
                    costs.len() - 1
                });
                (var, 1.0)
            })
            .collect();
        constraints.push((terms, 1.0));
    }
    // Scaled cost per schema, from any of its ground actions.
    let mut schema_cost: FastMap<u32, u32> = Default::default();
    for (action, &schema) in relaxed.schema_of.iter().enumerate() {
        schema_cost.entry(schema).or_insert(relaxed.costs[action]);
    }
    for group in groups {
        let mut terms: Vec<(usize, f64)> = Vec::new();
        for (schema, a) in tokens.writers(group.var, group.part) {
            if !relaxed.has_producer(schema) {
                continue;
            }
            let var = *schema_var.entry(schema).or_insert_with(|| {
                costs.push(f64::from(schema_cost[&schema]));
                costs.len() - 1
            });
            terms.push((var, f64::from(a)));
            for (&action, &var) in &action_var {
                if relaxed.schema_of[action] == schema {
                    terms.push((var, f64::from(a)));
                }
            }
        }
        constraints.push((terms, f64::from(group.k)));
    }
    landmark_lp(&costs, &constraints)
}

/// Net-change rows of a relaxed task, built once ([`ocseq`]).
pub(crate) struct NetChange {
    /// Per ground action: facts it may make true (its effect, unless it
    /// requires that very value).
    produces: Vec<Vec<usize>>,
    /// Per ground action: facts it certainly makes false (a required value
    /// of an instance it overwrites with another).
    consumes: Vec<Vec<usize>>,
}

impl NetChange {
    pub(crate) fn new(relaxed: &Relaxed) -> NetChange {
        let n = relaxed.schema_of.len();
        let mut produces = Vec::with_capacity(n);
        let mut consumes = Vec::with_capacity(n);
        for action in 0..n {
            let (pre, eff) = relaxed.task.action(action);
            let mut p = Vec::new();
            let mut c = Vec::new();
            for &e in eff {
                let Some(fe) = relaxed.fact(e) else { continue };
                let required = pre.iter().copied().find(|&q| {
                    relaxed
                        .fact(q)
                        .is_some_and(|fq| fq.var == fe.var && fq.inv == fe.inv)
                });
                match required {
                    Some(q) if q == e => {}
                    Some(q) => {
                        p.push(e);
                        c.push(q);
                    }
                    None => p.push(e),
                }
            }
            produces.push(p);
            consumes.push(c);
        }
        NetChange { produces, consumes }
    }
}

/// Most LP columns [`ocseq`] builds; larger tasks fall back on `TLMCUT`.
const OCSEQ_COLUMNS: usize = 20_000;

/// Most LP columns [`SeqLp`] builds (`POTOROO_LFDR_SEQ_COLUMNS`, default
/// [`OCSEQ_COLUMNS`]); larger tasks run without the net-change LP.
fn seq_columns() -> usize {
    static N: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("POTOROO_LFDR_SEQ_COLUMNS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(OCSEQ_COLUMNS)
    })
}

/// The `OCSEQ` bound (scaled): [`oclp`]'s landmarks over the counts `Y_a` of
/// added ground actions, plus net-change constraints over the whole
/// completion, in which each committed step occurs exactly once: as one of
/// its schema's ground actions consistent with its bindings (`Z_{s,a}`,
/// free, `Σ_a Z_{s,a} = 1`). For each fact `f`,
/// `Σ_{a may produce f} (Y_a + Z_a) − Σ_{a certainly consumes f} (Y_a + Z_a)
/// >= [f in goal] − [f initially true]`, which every plan from the initial
/// state to the goal satisfies. `None`: too large, or no answer.
pub(crate) fn ocseq(
    net: &NetChange,
    relaxed: &Relaxed,
    tokens: &Tokens,
    cuts: &[Cut],
    groups: &[Deficiency],
    ctx: &super::plan::Ctx,
    plan: &super::plan::Plan,
) -> Option<f64> {
    use super::plan::GOAL_ID;
    let n = relaxed.schema_of.len();
    // Committed steps' candidate ground actions: every condition's fact
    // agrees with the step's bindings.
    let mut committed: Vec<Vec<usize>> = Vec::with_capacity(plan.num_steps());
    for step in 1..=plan.num_steps() {
        let candidates = step_candidates(relaxed, ctx, plan, step);
        if candidates.is_empty() {
            return None;
        }
        committed.push(candidates);
    }
    let columns = n + committed.iter().map(Vec::len).sum::<usize>();
    if columns > OCSEQ_COLUMNS {
        return None;
    }
    // Columns: Y_a (cost) for every ground action, then Z per committed step.
    let mut costs: Vec<f64> = relaxed.costs.iter().map(|&c| f64::from(c)).collect();
    let mut column_action: Vec<usize> = (0..n).collect();
    let mut committed_columns: Vec<Vec<usize>> = Vec::new();
    for candidates in &committed {
        let mut cols = Vec::with_capacity(candidates.len());
        for &a in candidates {
            cols.push(costs.len());
            costs.push(0.0);
            column_action.push(a);
        }
        committed_columns.push(cols);
    }
    let mut constraints: Vec<(Vec<(usize, f64)>, f64)> = Vec::new();
    // Each committed step occurs once.
    for cols in &committed_columns {
        constraints.push((cols.iter().map(|&c| (c, 1.0)).collect(), 1.0));
        constraints.push((cols.iter().map(|&c| (c, -1.0)).collect(), -1.0));
    }
    // Landmarks over added steps.
    // (A cut naming a node's own extra action, beyond the ground actions,
    // could be met by a committed step: left out.)
    for cut in cuts {
        if cut.operators.iter().all(|&a| a < n) {
            constraints.push((cut.operators.iter().map(|&a| (a, 1.0)).collect(), 1.0));
        }
    }
    for group in groups {
        let mut terms = Vec::new();
        for (schema, a) in tokens.writers(group.var, group.part) {
            for &action in &relaxed.actions_of[schema as usize] {
                terms.push((action as usize, f64::from(a)));
            }
        }
        constraints.push((terms, f64::from(group.k)));
    }
    // Net change per fact.
    let mut required: FastMap<usize, f64> = Default::default();
    for &f in &relaxed.initial {
        *required.entry(f).or_insert(0.0) -= 1.0;
    }
    for g in &ctx.task.goal {
        if !g.ground() {
            continue;
        }
        if let Some(ids) = relaxed.admitted(ctx, plan, GOAL_ID, g, 1) {
            if let [id] = ids.as_slice() {
                *required.entry(*id).or_insert(0.0) += 1.0;
            }
        }
    }
    let mut rows: FastMap<usize, Vec<(usize, f64)>> = Default::default();
    for (column, &a) in column_action.iter().enumerate() {
        for &f in &net.produces[a] {
            rows.entry(f).or_default().push((column, 1.0));
        }
        for &f in &net.consumes[a] {
            rows.entry(f).or_default().push((column, -1.0));
        }
    }
    for (f, terms) in rows {
        let bound = required.get(&f).copied().unwrap_or(0.0);
        // Rows without a consumer and nothing to produce say nothing.
        if bound <= 0.0 && terms.iter().all(|(_, c)| *c > 0.0) {
            continue;
        }
        constraints.push((terms, bound));
    }
    // A costed column with no positive coefficient is zero in some optimum
    // (raising it only tightens rows): drop it. Free columns (`Z`) stay.
    let mut positive = vec![false; costs.len()];
    for (terms, _) in &constraints {
        for &(c, a) in terms {
            if a > 0.0 {
                positive[c] = true;
            }
        }
    }
    let keep: Vec<bool> = (0..costs.len())
        .map(|c| positive[c] || costs[c] == 0.0)
        .collect();
    let mut remap = vec![usize::MAX; costs.len()];
    let mut kept_costs = Vec::new();
    for c in 0..costs.len() {
        if keep[c] {
            remap[c] = kept_costs.len();
            kept_costs.push(costs[c]);
        }
    }
    let constraints: Vec<(Vec<(usize, f64)>, f64)> = constraints
        .into_iter()
        .map(|(terms, bound)| {
            (
                terms
                    .into_iter()
                    .filter(|(c, _)| keep[*c])
                    .map(|(c, a)| (remap[c], a))
                    .collect(),
                bound,
            )
        })
        .collect();
    let costs = kept_costs;
    sparse_lp(&costs, &constraints)
}

/// As [`landmark_lp`], straight on microlp's sparse interface (no
/// expression building): the per-node solver for [`ocseq`].
fn sparse_lp(costs: &[f64], constraints: &[(Vec<(usize, f64)>, f64)]) -> Option<f64> {
    use microlp::{ComparisonOp, LinearExpr, OptimizationDirection, Problem};
    if constraints
        .iter()
        .any(|(terms, bound)| terms.is_empty() && *bound > 0.0)
    {
        return None;
    }
    let mut problem = Problem::new(OptimizationDirection::Minimize);
    let vars: Vec<_> = costs
        .iter()
        .map(|&c| problem.add_var(c, (0.0, f64::INFINITY)))
        .collect();
    for (terms, bound) in constraints {
        if terms.is_empty() {
            continue;
        }
        let expr: LinearExpr = terms.iter().map(|&(v, a)| (vars[v], a)).collect();
        problem.add_constraint(expr, ComparisonOp::Ge, *bound);
    }
    problem.solve().ok().map(|solution| solution.objective())
}

/// The ground actions a committed step may be: those of its schema whose
/// every condition has a precondition fact of the same variable that agrees
/// with the step's bindings (preconditions are not in condition order).
fn step_candidates(
    relaxed: &Relaxed,
    ctx: &super::plan::Ctx,
    plan: &super::plan::Plan,
    step: usize,
) -> Vec<usize> {
    use super::binds::Resolved;
    use super::task::LValue;
    use crate::terms::Term;
    let b = &plan.bindings;
    let schema_index = plan.bindings.steps()[step - 1] as usize;
    let schema = &ctx.task.schemas[schema_index];
    let agrees = |t: &Term, o: crate::terms::Object| match b.resolve(*t, step) {
        Resolved::Object(x) => x == o,
        Resolved::Class(k) => b.domain(k).contains(o),
    };
    relaxed.actions_of[schema_index]
        .iter()
        .map(|&a| a as usize)
        .filter(|&a| {
            let (pre, _) = relaxed.task.action(a);
            schema.conditions.iter().all(|c| {
                pre.iter().any(|&q| {
                    let Some(f) = relaxed.fact(q) else {
                        return false;
                    };
                    f.var == c.var
                        && f.inv.iter().zip(&c.inv).all(|(o, t)| agrees(t, *o))
                        && match (&f.value, &c.value) {
                            (
                                Some((part, args)),
                                LValue::Part {
                                    part: cp,
                                    args: cargs,
                                },
                            ) => part == cp && args.iter().zip(cargs).all(|(o, t)| agrees(t, *o)),
                            (None, LValue::None) => true,
                            _ => false,
                        }
                })
            })
        })
        .collect()
}

/// `SEQ`: the net-change LP over all occurrences `X_a` of ground actions,
/// solved incrementally ([`SeqLp::value`]).
///
/// The columns and the net-change rows are fixed per task: for each fact,
/// `Σ_{a may produce f} X_a − Σ_{a certainly consumes f} X_a >= [f in goal]
/// − [f initially true]`. A plan adds rows its every completion satisfies:
/// each committed step occurs at least once among the ground actions its
/// bindings allow, and each schema at least as often as it has committed
/// steps. Minimising `Σ c_a X_a` bounds the completion's total cost, so the
/// optimum less the plan's cost bounds the cost of the steps it adds. A
/// plan's rows extend its parent's, so a child's LP is its parent's solved
/// LP plus a few rows, re-solved by dual simplex.
#[allow(clippy::type_complexity)]
pub(crate) struct SeqLp {
    /// The solved task LP, or `None` when too large or unsolvable.
    root: Option<microlp::Solution>,
    vars: Vec<microlp::Variable>,
    /// The solved LP of the plan being expanded.
    parent: std::cell::RefCell<Option<std::rc::Rc<microlp::Solution>>>,
    /// Recently evaluated plans' solved LPs by their rows' keys, oldest
    /// first: a plan expanded soon after it was generated starts from its own.
    solved: std::cell::RefCell<SolvedCache>,
    /// A committed step's row by its schema and the resolution of the
    /// schema's variables ([`step_candidates`] depends on nothing else):
    /// the row's key and candidates (empty: no ground action).
    rows: std::cell::RefCell<FastMap<Vec<u32>, (u64, std::rc::Rc<[usize]>)>>,
    /// Producer rows for committed steps' conditions (`POTOROO_LFDR_SEQ_COND=1`,
    /// off by default; [`SeqLp::cond_rows`]): per fact, the ground actions that
    /// may produce it, and the rows by step key and condition.
    producers: Option<Vec<Vec<u32>>>,
    initial: Vec<bool>,
    cond_cache: std::cell::RefCell<FastMap<Vec<u32>, Option<SeqRow>>>,
}

/// One plan row: a key, its terms over action columns, its bound.
type SeqRow = (u64, std::rc::Rc<[usize]>, f64);

/// Entries [`SeqLp`] caches before it starts over.
const SEQ_ROW_CACHE: usize = 1 << 16;

/// Solved LPs [`SeqLp`] keeps (`POTOROO_LFDR_SEQ_CACHE`).
fn seq_solved_cache() -> usize {
    static N: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("POTOROO_LFDR_SEQ_CACHE")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(8)
    })
}

/// [`SeqLp::solved`]: solved LPs by their rows' keys, in insertion order.
#[derive(Default)]
struct SolvedCache {
    map: FastMap<Vec<u64>, std::rc::Rc<microlp::Solution>>,
    order: std::collections::VecDeque<Vec<u64>>,
    hits: usize,
    misses: usize,
}

impl SolvedCache {
    fn insert(&mut self, keys: Vec<u64>, solution: std::rc::Rc<microlp::Solution>) {
        let cap = seq_solved_cache();
        if cap == 0 || self.map.contains_key(&keys) {
            return;
        }
        while self.order.len() >= cap {
            if let Some(old) = self.order.pop_front() {
                self.map.remove(&old);
            }
        }
        self.order.push_back(keys.clone());
        self.map.insert(keys, solution);
    }
}

impl Drop for SeqLp {
    fn drop(&mut self) {
        let solved = self.solved.borrow();
        if std::env::var_os("POTOROO_LFDR_SEQ_STATS").is_some() {
            eprintln!(
                "SEQ begin cache: {} hits, {} misses",
                solved.hits, solved.misses
            );
        }
    }
}

impl SeqLp {
    /// `cond`: also add producer rows for committed steps' conditions
    /// ([`SeqLp::cond_rows`]).
    pub(crate) fn new(
        net: &NetChange,
        relaxed: &Relaxed,
        ctx: &super::plan::Ctx,
        plan: &super::plan::Plan,
        cond: bool,
    ) -> SeqLp {
        use microlp::{ComparisonOp, LinearExpr, OptimizationDirection, Problem};
        let n = relaxed.schema_of.len();
        let mut problem = Problem::new(OptimizationDirection::Minimize);
        let vars: Vec<_> = (0..n)
            .map(|a| problem.add_var(f64::from(relaxed.costs[a]), (0.0, f64::INFINITY)))
            .collect();
        if std::env::var_os("POTOROO_LFDR_SEQ_STATS").is_some() {
            eprintln!("SEQ columns: {n} (limit {})", seq_columns());
        }
        if n > seq_columns() {
            return SeqLp {
                root: None,
                vars,
                parent: Default::default(),
                solved: Default::default(),
                rows: Default::default(),
                producers: None,
                initial: Vec::new(),
                cond_cache: Default::default(),
            };
        }
        let mut required: FastMap<usize, f64> = Default::default();
        for &f in &relaxed.initial {
            *required.entry(f).or_insert(0.0) -= 1.0;
        }
        for g in &ctx.task.goal {
            if g.ground() {
                if let Some(ids) = relaxed.admitted(ctx, plan, super::plan::GOAL_ID, g, 1) {
                    if let [id] = ids.as_slice() {
                        *required.entry(*id).or_insert(0.0) += 1.0;
                    }
                }
            }
        }
        let mut rows: FastMap<usize, Vec<(usize, f64)>> = Default::default();
        for a in 0..n {
            for &f in &net.produces[a] {
                rows.entry(f).or_default().push((a, 1.0));
            }
            for &f in &net.consumes[a] {
                rows.entry(f).or_default().push((a, -1.0));
            }
        }
        let mut keys: Vec<usize> = rows.keys().copied().collect();
        keys.sort_unstable();
        for f in keys {
            let terms = &rows[&f];
            let bound = required.get(&f).copied().unwrap_or(0.0);
            if bound <= 0.0 && terms.iter().all(|(_, c)| *c > 0.0) {
                continue;
            }
            let expr: LinearExpr = terms.iter().map(|&(a, c)| (vars[a], c)).collect();
            problem.add_constraint(expr, ComparisonOp::Ge, bound);
        }
        let started = std::time::Instant::now();
        let root = problem.solve().ok();
        if std::env::var_os("POTOROO_LFDR_SEQ_STATS").is_some() {
            eprintln!(
                "SEQ root LP: {:.2}s, objective {:?}",
                started.elapsed().as_secs_f64(),
                root.as_ref()
                    .map(|r| r.objective() / f64::from(super::relaxed::SCALE))
            );
        }
        let (producers, initial) = if cond {
            let facts = relaxed.task.num_facts();
            let mut producers = vec![Vec::new(); facts];
            for (a, produces) in net.produces[..n].iter().enumerate() {
                for &f in produces {
                    producers[f].push(a as u32);
                }
            }
            let mut initial = vec![false; facts];
            for &f in &relaxed.initial {
                initial[f] = true;
            }
            (Some(producers), initial)
        } else {
            (None, Vec::new())
        };
        SeqLp {
            root,
            vars,
            parent: Default::default(),
            solved: Default::default(),
            rows: Default::default(),
            producers,
            initial,
            cond_cache: Default::default(),
        }
    }

    /// The plan's rows, sorted by key; `None` when a committed step has no
    /// ground action (no completion).
    fn rows(
        &self,
        relaxed: &Relaxed,
        ctx: &super::plan::Ctx,
        plan: &super::plan::Plan,
    ) -> Option<Vec<SeqRow>> {
        use super::binds::Resolved;
        use std::hash::{Hash, Hasher};
        let mut out: Vec<SeqRow> = Vec::new();
        let mut per_schema: FastMap<usize, usize> = Default::default();
        let mut cache = self.rows.borrow_mut();
        let mut key: Vec<u32> = Vec::new();
        for step in 1..=plan.num_steps() {
            let schema_index = plan.bindings.steps()[step - 1] as usize;
            let schema = &ctx.task.schemas[schema_index];
            key.clear();
            key.push(schema_index as u32);
            for v in schema.var_base..schema.var_base + schema.var_count {
                match plan.bindings.resolve(
                    crate::terms::Term::Variable(crate::terms::Variable(v)),
                    step,
                ) {
                    Resolved::Object(o) => key.extend([0, o.0]),
                    Resolved::Class(k) => {
                        let domain = plan.bindings.domain(k);
                        key.extend([1, domain.len() as u32]);
                        key.extend(domain.iter().map(|o| o.0));
                    }
                }
            }
            let (hash, candidates) = match cache.get(&key) {
                Some(row) => row.clone(),
                None => {
                    let candidates = step_candidates(relaxed, ctx, plan, step);
                    let mut h = crate::fasthash::FxHasher::default();
                    0u8.hash(&mut h);
                    candidates.hash(&mut h);
                    let row = (h.finish(), std::rc::Rc::<[usize]>::from(candidates));
                    if cache.len() >= SEQ_ROW_CACHE {
                        cache.clear();
                    }
                    cache.insert(key.clone(), row.clone());
                    row
                }
            };
            if candidates.is_empty() {
                return None;
            }
            *per_schema.entry(schema_index).or_insert(0) += 1;
            out.push((hash, candidates, 1.0));
            if self.producers.is_some() && !self.cond_rows(relaxed, ctx, plan, step, &mut out) {
                return None;
            }
        }
        for (schema, count) in per_schema {
            if count < 2 {
                continue;
            }
            let mut h = crate::fasthash::FxHasher::default();
            1u8.hash(&mut h);
            schema.hash(&mut h);
            count.hash(&mut h);
            let terms: std::rc::Rc<[usize]> = relaxed.actions_of[schema]
                .iter()
                .map(|&a| a as usize)
                .collect();
            out.push((h.finish(), terms, count as f64));
        }
        out.sort_by_key(|r| r.0);
        out.dedup_by_key(|r| r.0);
        Some(out)
    }

    /// Producer rows for the conditions of committed step `step`
    /// (`POTOROO_LFDR_SEQ_COND=1`): when no ground fact a condition admits
    /// holds initially, every completion has a step that makes one of them
    /// true, a ground action that writes it without requiring it (the first
    /// such write after the initial state), so
    /// `Σ_{a may produce f ∈ A} X_a >= 1`. Net change alone gives a prevail
    /// condition nothing. Rows are kept for linked conditions too: bindings
    /// only narrow `A`, so a child's row implies its parent's, which
    /// incremental solving relies on. `false`: some condition has no
    /// producer, so the plan has no completion.
    fn cond_rows(
        &self,
        relaxed: &Relaxed,
        ctx: &super::plan::Ctx,
        plan: &super::plan::Plan,
        step: usize,
        out: &mut Vec<SeqRow>,
    ) -> bool {
        use super::binds::Resolved;
        use std::hash::{Hash, Hasher};
        let Some(producers) = &self.producers else {
            return true;
        };
        let schema_index = plan.bindings.steps()[step - 1] as usize;
        let schema = &ctx.task.schemas[schema_index];
        // Key: the schema, each variable's object or domain, and which
        // variables share a class (codesignation narrows what is admitted).
        let mut key: Vec<u32> = vec![schema_index as u32];
        let mut classes: Vec<super::binds::ClassId> = Vec::new();
        for v in schema.var_base..schema.var_base + schema.var_count {
            match plan.bindings.resolve(
                crate::terms::Term::Variable(crate::terms::Variable(v)),
                step,
            ) {
                Resolved::Object(o) => key.extend([0, o.0]),
                Resolved::Class(k) => {
                    let position = classes.iter().position(|c| *c == k).unwrap_or_else(|| {
                        classes.push(k);
                        classes.len() - 1
                    });
                    let domain = plan.bindings.domain(k);
                    key.extend([1, position as u32, domain.len() as u32]);
                    key.extend(domain.iter().map(|o| o.0));
                }
            }
        }
        let mut cache = self.cond_cache.borrow_mut();
        if cache.len() >= SEQ_ROW_CACHE {
            cache.clear();
        }
        let mut admitted = Vec::new();
        let mut terms: Vec<usize> = Vec::new();
        for (ci, condition) in schema.conditions.iter().enumerate() {
            key.push(u32::MAX - ci as u32);
            let row = cache.entry(key.clone()).or_insert_with(|| {
                admitted.clear();
                if !relaxed.admitted_into(
                    ctx,
                    plan,
                    step,
                    condition,
                    super::relaxed::ADMIT_LIMIT,
                    &mut Default::default(),
                    &mut admitted,
                ) || admitted.iter().any(|&f| self.initial[f])
                {
                    return None;
                }
                terms.clear();
                for &f in &admitted {
                    terms.extend(producers[f].iter().map(|&a| a as usize));
                }
                terms.sort_unstable();
                terms.dedup();
                let mut h = crate::fasthash::FxHasher::default();
                2u8.hash(&mut h);
                terms.hash(&mut h);
                Some((
                    h.finish(),
                    std::rc::Rc::<[usize]>::from(terms.as_slice()),
                    1.0,
                ))
            });
            key.pop();
            if let Some(row) = row {
                if row.1.is_empty() {
                    return false;
                }
                out.push(row.clone());
            }
        }
        true
    }

    /// Whether `solution` satisfies `row`.
    fn satisfies(&self, solution: &microlp::Solution, (_, terms, bound): &SeqRow) -> bool {
        terms.iter().map(|&a| solution[self.vars[a]]).sum::<f64>() >= bound - 1e-9
    }

    /// Solves `base` plus `rows` by constraint generation: only the rows the
    /// current optimum violates are added, until it violates none (it is then
    /// optimal with all of them). `Unchanged` when `base`'s optimum already
    /// satisfies every row (no clone).
    fn solve(&self, base: &microlp::Solution, rows: &[SeqRow]) -> Solved {
        let mut current: Option<microlp::Solution> = None;
        loop {
            let at = current.as_ref().unwrap_or(base);
            let violated: Vec<&SeqRow> = rows.iter().filter(|r| !self.satisfies(at, r)).collect();
            if violated.is_empty() {
                return match current {
                    Some(solution) => Solved::Optimal(Box::new(solution)),
                    None => Solved::Unchanged,
                };
            }
            let mut next = at.clone();
            for (_, terms, bound) in violated {
                let expr: microlp::LinearExpr =
                    terms.iter().map(|&a| (self.vars[a], 1.0)).collect();
                next = match next.add_constraint_bordered(expr, microlp::ComparisonOp::Ge, *bound) {
                    Ok(next) => next,
                    Err(microlp::Error::Infeasible) => return Solved::Infeasible,
                    Err(_) => return Solved::Failed,
                };
            }
            current = Some(next);
        }
    }

    #[cfg(test)]
    pub(crate) fn parent_mut(
        &self,
    ) -> std::cell::RefMut<'_, Option<std::rc::Rc<microlp::Solution>>> {
        self.parent.borrow_mut()
    }

    /// Solves and keeps the LP of the plan about to be expanded, for its
    /// children.
    pub(crate) fn begin(
        &self,
        relaxed: &Relaxed,
        ctx: &super::plan::Ctx,
        plan: &super::plan::Plan,
    ) {
        *self.parent.borrow_mut() = None;
        let (Some(root), Some(rows)) = (&self.root, self.rows(relaxed, ctx, plan)) else {
            return;
        };
        let keys: Vec<u64> = rows.iter().map(|r| r.0).collect();
        let mut solved = self.solved.borrow_mut();
        if let Some(solution) = solved.map.get(&keys) {
            *self.parent.borrow_mut() = Some(solution.clone());
            solved.hits += 1;
            return;
        }
        solved.misses += 1;
        *self.parent.borrow_mut() = match self.solve(root, &rows) {
            Solved::Optimal(solution) => Some(std::rc::Rc::new(*solution)),
            Solved::Unchanged => Some(std::rc::Rc::new(root.clone())),
            Solved::Infeasible | Solved::Failed => None,
        };
    }

    /// The bound (scaled) on the cost of the steps a completion of `plan`
    /// adds; `Some(INFINITY)` when it has none, `None` when unknown.
    ///
    /// From the expanded plan's LP when there is one: its rows are implied
    /// by the child's (a step's candidates only shrink, a schema's count only
    /// grows), so the LP with the child's rows has the same optimum with or
    /// without them.
    pub(crate) fn value(
        &self,
        relaxed: &Relaxed,
        ctx: &super::plan::Ctx,
        plan: &super::plan::Plan,
    ) -> Option<f64> {
        let spent = plan.cost as f64 * f64::from(super::relaxed::SCALE);
        let root = self.root.as_ref()?;
        let Some(rows) = self.rows(relaxed, ctx, plan) else {
            return Some(f64::INFINITY);
        };
        let parent = self.parent.borrow();
        let base = parent.as_deref().unwrap_or(root);
        // The plan's LP, for `begin` should the plan be expanded: a solution
        // whose rows its rows imply, optimal with all of them.
        let (objective, solution) = match self.solve(base, &rows) {
            Solved::Optimal(solution) => (solution.objective(), std::rc::Rc::new(*solution)),
            Solved::Unchanged => match parent.as_ref() {
                Some(parent) => (base.objective(), parent.clone()),
                None => return Some((base.objective() - spent).max(0.0)),
            },
            Solved::Infeasible => return Some(f64::INFINITY),
            Solved::Failed => return None,
        };
        self.solved
            .borrow_mut()
            .insert(rows.iter().map(|r| r.0).collect(), solution);
        Some((objective - spent).max(0.0))
    }
}

/// [`SeqLp::solve`]'s outcome.
enum Solved {
    Optimal(Box<microlp::Solution>),
    /// The base's optimum satisfies every row.
    Unchanged,
    /// No completion.
    Infeasible,
    /// A solver failure.
    Failed,
}
