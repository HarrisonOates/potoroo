//! Dead-plan tests under study (`docs/dead-plans.md`).
//!
//! The compiled task of a plan is the Bercher, Geier & Biundo (KI 2013)
//! encoding with causal links compiled in as guards, exactly as
//! [`super::compiled_dump::encode`] writes it: a `done` flag per committed
//! step, set by a cost-0 copy of its operator that needs the flags of the
//! steps necessarily before it; a guard per link, raised by the producer
//! (initially, for links from the initial state) and lowered by the
//! consumer; every other operator or copy that threatens the link needs it
//! lowered. Every completion of the plan linearises to a plan of this task
//! (`docs/causal-delete-heuristic.md`, §3), so a plan whose compiled task is
//! unsolvable has no completion.

use super::*;

/// The compiled task as an FDR task: the original variables, then one
/// `done` variable per step (newest first), then one guard per link (newest
/// first). Goals: the task goals and every `done` flag.
pub(super) fn compiled_task(task: &Task, plan: &PartialPlan) -> Task {
    let steps: Vec<Step> = plan.steps().copied().collect();
    let links: Vec<CausalLink> = plan.links().copied().collect();
    let n = task.variables.len();
    let done = |i: usize| n + i;
    let guard = |l: usize| n + steps.len() + l;
    let threatens = |op: &crate::fdr::Operator, link: &CausalLink| {
        op.effects.iter().any(|e| {
            e.conditions.is_empty()
                && e.variable == link.condition.variable
                && (plan.positive_threats || e.post != link.condition.value)
        })
    };
    let flag = |name: String| crate::fdr::Variable {
        name,
        values: vec!["0".into(), "1".into()],
    };
    let mut variables = task.variables.clone();
    variables.extend(steps.iter().map(|s| flag(format!("done{}", s.id))));
    variables.extend((0..links.len()).map(|l| flag(format!("guard{l}"))));
    let mut initial = task.initial.clone();
    initial.extend(steps.iter().map(|_| 0));
    initial.extend(links.iter().map(|l| usize::from(l.producer == INIT_ID)));
    let mut goals = task.goals.clone();
    goals.extend((0..steps.len()).map(|i| Fact::new(done(i), 1)));
    let mut operators = Vec::with_capacity(task.operators.len() + steps.len());
    for op in &task.operators {
        let mut op = op.clone();
        for (l, link) in links.iter().enumerate() {
            if threatens(&op, link) {
                op.prevail.push(Fact::new(guard(l), 0));
            }
        }
        operators.push(op);
    }
    for (i, s) in steps.iter().enumerate() {
        let mut op = task.operators[s.operator].clone();
        op.cost = 0;
        for (j, t) in steps.iter().enumerate() {
            if is_ordered_before(&plan.orderings, t.id, s.id) {
                op.prevail.push(Fact::new(done(j), 1));
            }
        }
        let mut extra = vec![crate::fdr::Effect {
            conditions: vec![],
            variable: done(i),
            pre: Some(0),
            post: 1,
        }];
        for (l, link) in links.iter().enumerate() {
            if link.producer == s.id {
                extra.push(crate::fdr::Effect {
                    conditions: vec![],
                    variable: guard(l),
                    pre: Some(0),
                    post: 1,
                });
            } else if link.consumer == s.id {
                extra.push(crate::fdr::Effect {
                    conditions: vec![],
                    variable: guard(l),
                    pre: Some(1),
                    post: 0,
                });
            } else if threatens(&task.operators[s.operator], link) {
                op.prevail.push(Fact::new(guard(l), 0));
            }
        }
        op.effects.extend(extra);
        op.prevail.sort_unstable();
        op.prevail.dedup();
        operators.push(op);
    }
    Task {
        variables,
        mutex_groups: task.mutex_groups.clone(),
        initial,
        goals,
        operators,
        axioms: vec![],
    }
}

/// h^2 reachability by bit rows, for tasks without conditional effects or
/// axioms. `row[a]` holds every fact `b` with `{a, b}` h^2-reachable (the
/// diagonal marks reachable facts). An operator applies once every pair of
/// its preconditions is reachable; it then makes reachable each pair of its
/// effects, and each effect with every fact `c` reachable together with all
/// of its preconditions and on a variable it does not write (`c` persists).
/// Returns `Some(true)` when some goal fact or goal pair stays unreachable at
/// the fixpoint, `Some(false)` as soon as every goal pair is reachable, and
/// `None` once `work` (word operations, roughly) is spent.
pub(super) fn fast_h2_dead(task: &Task, work: usize) -> Option<bool> {
    let mut offsets = Vec::with_capacity(task.variables.len() + 1);
    let mut total = 0;
    for v in &task.variables {
        offsets.push(total);
        total += v.values.len();
    }
    offsets.push(total);
    let words = total.div_ceil(64);
    let idx = |f: Fact| offsets[f.variable] + f.value;
    // Per variable: a mask of its facts (to drop facts an effect overwrites).
    let var_mask = |v: usize| -> Vec<u64> {
        let mut m = vec![0u64; words];
        for f in offsets[v]..offsets[v + 1] {
            m[f / 64] |= 1 << (f % 64);
        }
        m
    };
    let mut ops = Vec::with_capacity(task.operators.len());
    for op in &task.operators {
        let pre: Vec<usize> = op.preconditions().into_iter().map(idx).collect();
        let eff: Vec<usize> = op.effects.iter().map(|e| idx(e.assignment())).collect();
        let mut clobber = vec![0u64; words];
        for e in &op.effects {
            for (w, m) in var_mask(e.variable).into_iter().enumerate() {
                clobber[w] |= m;
            }
        }
        ops.push(H2Op { pre, eff, clobber });
    }
    let init: Vec<usize> = task
        .initial
        .iter()
        .enumerate()
        .map(|(v, &x)| offsets[v] + x)
        .collect();
    let goals: Vec<usize> = task.goals.iter().map(|&g| idx(g)).collect();
    h2_fixpoint(total, &ops, &init, &goals, work)
}

/// The plan-independent part of the compiled task, so a check builds its
/// operators directly instead of cloning the task ([`compiled_task`] is the
/// reference it must agree with). Only for tasks without conditional
/// effects or axioms.
pub(super) struct CompiledStatic {
    offsets: Vec<usize>,
    facts: usize,
    pre: Vec<Vec<usize>>,
    eff: Vec<Vec<usize>>,
    eff_vars: Vec<Vec<usize>>,
    /// Variable -> `(operator, value written)`.
    writers: Vec<Vec<(usize, usize)>>,
    init: Vec<usize>,
    goals: Vec<usize>,
}

impl CompiledStatic {
    pub(super) fn new(task: &Task) -> Option<CompiledStatic> {
        if !task.axioms.is_empty()
            || task
                .operators
                .iter()
                .any(|o| o.effects.iter().any(|e| !e.conditions.is_empty()))
        {
            return None;
        }
        let mut offsets = Vec::with_capacity(task.variables.len() + 1);
        let mut facts = 0;
        for v in &task.variables {
            offsets.push(facts);
            facts += v.values.len();
        }
        offsets.push(facts);
        let idx = |f: Fact| offsets[f.variable] + f.value;
        let mut writers = vec![Vec::new(); task.variables.len()];
        for (o, op) in task.operators.iter().enumerate() {
            for e in &op.effects {
                writers[e.variable].push((o, e.post));
            }
        }
        Some(CompiledStatic {
            pre: task
                .operators
                .iter()
                .map(|o| o.preconditions().into_iter().map(idx).collect())
                .collect(),
            eff: task
                .operators
                .iter()
                .map(|o| o.effects.iter().map(|e| idx(e.assignment())).collect())
                .collect(),
            eff_vars: task
                .operators
                .iter()
                .map(|o| o.effects.iter().map(|e| e.variable).collect())
                .collect(),
            writers,
            init: task
                .initial
                .iter()
                .enumerate()
                .map(|(v, &x)| offsets[v] + x)
                .collect(),
            goals: task.goals.iter().map(|&g| idx(g)).collect(),
            offsets,
            facts,
        })
    }

    /// [`fast_h2_dead`] on [`compiled_task`]`(task, plan)`.
    pub(super) fn dead(&self, plan: &PartialPlan, work: usize) -> Option<bool> {
        let steps: Vec<Step> = plan.steps().copied().collect();
        let links: Vec<CausalLink> = plan.links().copied().collect();
        let n = self.facts;
        let k = steps.len();
        let total = n + 2 * k + 2 * links.len();
        let words = total.div_ceil(64);
        let done = |i: usize, v: usize| n + 2 * i + v;
        let guard = |l: usize, v: usize| n + 2 * k + 2 * l + v;
        let mask = |m: &mut Vec<u64>, lo: usize, hi: usize| {
            for f in lo..hi {
                m[f / 64] |= 1 << (f % 64);
            }
        };
        let positive = plan.positive_threats;
        // Per operator, the links it threatens.
        let mut threatened: Vec<Vec<usize>> = vec![Vec::new(); self.pre.len()];
        for (l, link) in links.iter().enumerate() {
            let value = link.condition.value;
            for &(o, post) in &self.writers[link.condition.variable] {
                if (positive || post != value) && threatened[o].last() != Some(&l) {
                    threatened[o].push(l);
                }
            }
        }
        let mut ops = Vec::with_capacity(self.pre.len() + k);
        for o in 0..self.pre.len() {
            let mut pre = self.pre[o].clone();
            pre.extend(threatened[o].iter().map(|&l| guard(l, 0)));
            let mut clobber = vec![0u64; words];
            for &v in &self.eff_vars[o] {
                mask(&mut clobber, self.offsets[v], self.offsets[v + 1]);
            }
            ops.push(H2Op {
                pre,
                eff: self.eff[o].clone(),
                clobber,
            });
        }
        for (i, s) in steps.iter().enumerate() {
            let o = s.operator;
            let mut pre = self.pre[o].clone();
            let mut eff = self.eff[o].clone();
            let mut clobber = vec![0u64; words];
            for &v in &self.eff_vars[o] {
                mask(&mut clobber, self.offsets[v], self.offsets[v + 1]);
            }
            for (j, t) in steps.iter().enumerate() {
                if is_ordered_before(&plan.orderings, t.id, s.id) {
                    pre.push(done(j, 1));
                }
            }
            pre.push(done(i, 0));
            eff.push(done(i, 1));
            mask(&mut clobber, done(i, 0), done(i, 0) + 2);
            for (l, link) in links.iter().enumerate() {
                if link.producer == s.id {
                    pre.push(guard(l, 0));
                    eff.push(guard(l, 1));
                    mask(&mut clobber, guard(l, 0), guard(l, 0) + 2);
                } else if link.consumer == s.id {
                    pre.push(guard(l, 1));
                    eff.push(guard(l, 0));
                    mask(&mut clobber, guard(l, 0), guard(l, 0) + 2);
                } else if threatened[o].contains(&l) {
                    pre.push(guard(l, 0));
                }
            }
            pre.sort_unstable();
            pre.dedup();
            ops.push(H2Op { pre, eff, clobber });
        }
        let mut init = self.init.clone();
        init.extend((0..k).map(|i| done(i, 0)));
        init.extend(
            links
                .iter()
                .enumerate()
                .map(|(l, link)| guard(l, usize::from(link.producer == INIT_ID))),
        );
        let mut goals = self.goals.clone();
        goals.extend((0..k).map(|i| done(i, 1)));
        h2_fixpoint(total, &ops, &init, &goals, work)
    }
}

/// One operator for [`h2_fixpoint`], over fact indices.
pub(super) struct H2Op {
    pre: Vec<usize>,
    eff: Vec<usize>,
    /// Facts the operator cannot keep: every fact of a written variable.
    clobber: Vec<u64>,
}

/// The fixpoint of [`fast_h2_dead`] over `total` facts.
fn h2_fixpoint(
    total: usize,
    ops: &[H2Op],
    init: &[usize],
    goals: &[usize],
    work: usize,
) -> Option<bool> {
    let words = total.div_ceil(64);
    let mut row = vec![vec![0u64; words]; total];
    let set = |row: &mut Vec<Vec<u64>>, a: usize, b: usize| -> bool {
        let fresh = row[a][b / 64] & (1 << (b % 64)) == 0;
        row[a][b / 64] |= 1 << (b % 64);
        row[b][a / 64] |= 1 << (a % 64);
        fresh
    };
    let get = |row: &Vec<Vec<u64>>, a: usize, b: usize| row[a][b / 64] & (1 << (b % 64)) != 0;
    for &a in init {
        for &b in init {
            set(&mut row, a, b);
        }
    }
    let goals_reached = |row: &Vec<Vec<u64>>| {
        goals
            .iter()
            .enumerate()
            .all(|(i, &a)| goals[i..].iter().all(|&b| get(row, a, b)))
    };
    let mut spent = 0usize;
    let mut applied = vec![false; ops.len()];
    let mut keep = vec![0u64; words];
    let mut valid = vec![0u64; words];
    for f in 0..total {
        valid[f / 64] |= 1 << (f % 64);
    }
    // Semi-naive: an operator's outcome depends only on its precondition
    // rows (and, without preconditions, on the diagonal), so it is skipped
    // while none of them changed since it was last processed.
    let mut clock = 1u64;
    let mut stamp = vec![1u64; total];
    let mut diag_stamp = 1u64;
    let mut seen = vec![0u64; ops.len()];
    loop {
        if goals_reached(&row) {
            return Some(false);
        }
        let mut changed = false;
        for (o, op) in ops.iter().enumerate() {
            spent += 1 + op.pre.len();
            let stale = if op.pre.is_empty() {
                diag_stamp >= seen[o]
            } else {
                op.pre.iter().any(|&p| stamp[p] >= seen[o])
            };
            if !stale {
                continue;
            }
            clock += 1;
            seen[o] = clock;
            if !applied[o] {
                let ok = op
                    .pre
                    .iter()
                    .enumerate()
                    .all(|(i, &p)| op.pre[i..].iter().all(|&q| get(&row, p, q)));
                if !ok {
                    continue;
                }
                applied[o] = true;
                for (i, &a) in op.eff.iter().enumerate() {
                    for &b in &op.eff[i..] {
                        if set(&mut row, a, b) {
                            changed = true;
                            stamp[a] = clock;
                            stamp[b] = clock;
                            if a == b {
                                diag_stamp = clock;
                            }
                        }
                    }
                }
            }
            // Facts that persist next to every effect: reachable with each
            // precondition, on a variable the operator does not write.
            for (w, k) in keep.iter_mut().enumerate() {
                *k = !op.clobber[w] & valid[w];
            }
            if op.pre.is_empty() {
                for (f, r) in row.iter().enumerate() {
                    if r[f / 64] & (1 << (f % 64)) == 0 {
                        keep[f / 64] &= !(1 << (f % 64));
                    }
                }
            }
            for &p in &op.pre {
                for (w, k) in keep.iter_mut().enumerate() {
                    *k &= row[p][w];
                }
            }
            spent += words * (op.pre.len() + 1) * (op.eff.len() + 1);
            for &e in &op.eff {
                for w in 0..words {
                    let new = keep[w] & !row[e][w];
                    if new != 0 {
                        changed = true;
                        row[e][w] |= new;
                        stamp[e] = clock;
                        let mut bits = new;
                        while bits != 0 {
                            let b = w * 64 + bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            row[b][e / 64] |= 1 << (e % 64);
                            stamp[b] = clock;
                        }
                    }
                }
            }
            if spent > work {
                return None;
            }
        }
        if !changed {
            return Some(!goals_reached(&row));
        }
    }
}

/// h^2 on the compiled task: `Some(true)` when a goal fact or goal pair is
/// h^2-unreachable (the plan is dead), `Some(false)` when not, `None` when
/// the computation hit its limits. Uses [`fast_h2_dead`] when the task has
/// no conditional effects, else [`crate::h2`].
pub(super) fn compiled_h2_dead(task: &Task, plan: &PartialPlan, work: usize) -> Option<bool> {
    if task
        .operators
        .iter()
        .all(|o| o.effects.iter().all(|e| e.conditions.is_empty()))
    {
        return fast_h2_dead(&compiled_task(task, plan), work);
    }
    slow_h2_dead(task, plan, work)
}

/// [`compiled_h2_dead`] through the general [`crate::h2`] table.
pub(super) fn slow_h2_dead(task: &Task, plan: &PartialPlan, work: usize) -> Option<bool> {
    let compiled = compiled_task(task, plan);
    let limits = crate::h2::Limits { facts: 8192, work };
    let (table, _) = crate::h2::compute(&compiled, limits, |_| None);
    let table = table?;
    let mut offsets = Vec::with_capacity(compiled.variables.len());
    let mut total = 0;
    for v in &compiled.variables {
        offsets.push(total);
        total += v.values.len();
    }
    let goals: Vec<usize> = compiled
        .goals
        .iter()
        .map(|g| offsets[g.variable] + g.value)
        .collect();
    for (i, &a) in goals.iter().enumerate() {
        for &b in &goals[i..] {
            if !table.reachable(a, b) {
                return Some(true);
            }
        }
    }
    Some(false)
}

/// Where the compiled-h^2 dead-plan test runs (`POTOROO_DEADH2`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    /// On every popped plan before it is expanded; a dead plan gets no
    /// children.
    Pop,
    /// On every generated child before it is ranked; a dead child is
    /// dropped.
    Gen,
    /// As `Pop`, but only records the verdict (lineage `d ID`); search is
    /// unchanged.
    Shadow,
}

/// The compiled-h^2 dead-plan test (`POTOROO_DEADH2=pop|gen|shadow`, off by
/// default, ground tasks without axioms or conditional effects; `POTOROO_DEADH2_WORK` caps the h^2 work per check, default 2M;
/// over the cap the plan is kept).
pub(super) struct DeadH2 {
    pub(super) mode: Mode,
    work: usize,
    compiled: Option<CompiledStatic>,
    checks: Cell<u64>,
    dead: Cell<u64>,
    over: Cell<u64>,
    micros: Cell<u64>,
}

impl DeadH2 {
    pub(super) fn from_env(task: &Task) -> Option<DeadH2> {
        let mode = match std::env::var("POTOROO_DEADH2").ok()?.as_str() {
            "pop" => Mode::Pop,
            "gen" => Mode::Gen,
            "shadow" => Mode::Shadow,
            _ => return None,
        };
        // Axioms and conditional effects: off (`CompiledStatic::new` is
        // `None`). `LMCUTR` rejects conditional effects anyway, so the
        // general `crate::h2` path would go unexercised in search.
        let compiled = CompiledStatic::new(task)?;
        let work = std::env::var("POTOROO_DEADH2_WORK")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(2_000_000);
        Some(DeadH2 {
            mode,
            work,
            compiled: Some(compiled),
            checks: Cell::new(0),
            dead: Cell::new(0),
            over: Cell::new(0),
            micros: Cell::new(0),
        })
    }

    pub(super) fn is_dead(&self, task: &Task, plan: &PartialPlan) -> bool {
        let started = std::time::Instant::now();
        let verdict = match &self.compiled {
            Some(compiled) => compiled.dead(plan, self.work),
            None => compiled_h2_dead(task, plan, self.work),
        };
        self.micros
            .set(self.micros.get() + started.elapsed().as_micros() as u64);
        self.checks.set(self.checks.get() + 1);
        match verdict {
            Some(true) => {
                self.dead.set(self.dead.get() + 1);
                true
            }
            Some(false) => false,
            None => {
                self.over.set(self.over.get() + 1);
                false
            }
        }
    }
}

impl Drop for DeadH2 {
    fn drop(&mut self) {
        if cfg!(test) {
            return;
        }
        eprintln!(
            "deadh2: mode {:?} checks {} dead {} over-limit {} time {} ms",
            self.mode,
            self.checks.get(),
            self.dead.get(),
            self.over.get(),
            self.micros.get() / 1000
        );
    }
}

#[cfg(test)]
pub(super) fn score_all(
    task: &Task,
    plan: &PartialPlan,
    _mutexes: &crate::cutset::FactMutexes,
) -> String {
    let t = std::time::Instant::now();
    let slow = slow_h2_dead(task, plan, 200_000_000);
    let slow_us = t.elapsed().as_micros();
    let t = std::time::Instant::now();
    let fast = compiled_h2_dead(task, plan, usize::MAX);
    let us = t.elapsed().as_micros();
    if let Some(slow) = slow {
        assert_eq!(fast, Some(slow), "fast and general h^2 disagree");
    }
    let t = std::time::Instant::now();
    let direct = CompiledStatic::new(task).map(|c| c.dead(plan, usize::MAX));
    let direct_us = t.elapsed().as_micros();
    if let Some(direct) = direct {
        assert_eq!(direct, fast, "direct and task-built compiled h^2 disagree");
    }
    let v = |x: Option<bool>| u8::from(x == Some(true));
    format!(
        "ch2={} ch2_slow_us={slow_us} fh2={} fh2_us={us} dh2_us={direct_us}",
        v(slow),
        v(fast)
    )
}

impl DeadH2 {
    #[cfg(test)]
    pub(super) fn new(task: &Task, mode: Mode, work: usize) -> DeadH2 {
        DeadH2 {
            mode,
            work,
            compiled: CompiledStatic::new(task),
            checks: Cell::new(0),
            dead: Cell::new(0),
            over: Cell::new(0),
            micros: Cell::new(0),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fdr::{Effect, Operator, Variable};
    use crate::heuristics::FlawSelectionOrder;

    /// A random task over three variables with two or three values, five
    /// operators with one or two unconditional effects.
    fn random_task(random: &mut impl FnMut() -> u64) -> Task {
        let sizes: Vec<usize> = (0..3).map(|_| 2 + (random() % 2) as usize).collect();
        let mut task = Task {
            variables: sizes
                .iter()
                .enumerate()
                .map(|(v, &n)| Variable {
                    name: format!("v{v}"),
                    values: (0..n).map(|x| format!("x{x}")).collect(),
                })
                .collect(),
            mutex_groups: vec![],
            initial: sizes.iter().map(|&n| (random() as usize) % n).collect(),
            goals: vec![],
            axioms: vec![],
            operators: vec![],
        };
        for (v, &size) in sizes.iter().enumerate() {
            if !random().is_multiple_of(3) {
                let value = (random() as usize) % size;
                task.goals.push(Fact::new(v, value));
            }
        }
        for op in 0..5 {
            let variable = (random() % 3) as usize;
            let pre = if random().is_multiple_of(2) {
                Some((random() as usize) % sizes[variable])
            } else {
                None
            };
            let post = (random() as usize) % sizes[variable];
            let mut effects = vec![Effect {
                conditions: vec![],
                variable,
                pre,
                post,
            }];
            if random().is_multiple_of(2) {
                let other = (variable + 1 + (random() % 2) as usize) % 3;
                let post = (random() as usize) % sizes[other];
                effects.push(Effect {
                    conditions: vec![],
                    variable: other,
                    pre: None,
                    post,
                });
            }
            let mut prevail = Vec::new();
            for (v, &size) in sizes.iter().enumerate() {
                if random().is_multiple_of(2) && !effects.iter().any(|e| e.variable == v) {
                    prevail.push(Fact::new(v, (random() as usize) % size));
                }
            }
            task.operators.push(Operator {
                name: format!("a{op}"),
                prevail,
                effects,
                cost: 1,
            });
        }
        task
    }

    /// Complete breadth-first search of a (compiled) task: its optimal plan
    /// length, or `None` when no goal state is reachable.
    fn exact(task: &Task) -> Option<usize> {
        let goal = |s: &Vec<usize>| task.goals.iter().all(|g| s[g.variable] == g.value);
        let mut seen = std::collections::HashMap::new();
        seen.insert(task.initial.clone(), 0usize);
        let mut queue = std::collections::VecDeque::from([task.initial.clone()]);
        while let Some(s) = queue.pop_front() {
            let d = seen[&s];
            if goal(&s) {
                return Some(d);
            }
            for op in &task.operators {
                if !op.preconditions().iter().all(|f| s[f.variable] == f.value) {
                    continue;
                }
                let mut next = s.clone();
                for e in &op.effects {
                    next[e.variable] = e.post;
                }
                if !seen.contains_key(&next) {
                    seen.insert(next.clone(), d + 1);
                    queue.push_back(next);
                }
            }
        }
        None
    }

    /// Soundness against a COMPLETE search of the compiled task, on every
    /// plan of (truncated) refinement trees of random tasks: a plan called
    /// dead has an unsolvable compiled task (h^2 never errs), the bit-row
    /// h^2 agrees with `crate::h2`, and every plan on the way to a valid
    /// complete plan has a solvable compiled task (the encoding never cuts
    /// off a completion).
    #[test]
    fn compiled_h2_dead_plans_have_unsolvable_compiled_tasks() {
        let mut seed = 31_337u64;
        let mut random = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed >> 33
        };
        let order = Parameters::default().flaw_orders[0].clone();
        let (mut plans, mut dead, mut unsolvable, mut beyond, mut on_paths) = (0, 0, 0, 0, 0);
        for _case in 0..300 {
            let task = random_task(&mut random);
            let planner = Planner::new(&task);
            // Depth-first with the path, so the ancestors of each valid
            // complete plan are known.
            let mut stack: Vec<(PartialPlan, usize)> = vec![(PartialPlan::initial(&task), 0)];
            let mut path: Vec<bool> = Vec::new(); // compiled-solvable per depth
            let mut seen = 0;
            while let Some((plan, depth)) = stack.pop() {
                seen += 1;
                if seen > 300 {
                    break;
                }
                path.truncate(depth);
                plans += 1;
                let solvable = exact(&compiled_task(&task, &plan)).is_some();
                unsolvable += usize::from(!solvable);
                let fast = compiled_h2_dead(&task, &plan, usize::MAX);
                let slow = slow_h2_dead(&task, &plan, usize::MAX);
                assert_eq!(fast, slow, "bit-row and general h^2 disagree");
                let direct = CompiledStatic::new(&task).unwrap().dead(&plan, usize::MAX);
                assert_eq!(fast, direct, "direct and task-built compiled h^2 disagree");
                if fast == Some(true) {
                    dead += 1;
                    assert!(!solvable, "h^2 called a solvable compiled task dead");
                    beyond += usize::from(planner.lmcut_estimate(&plan, true).is_some());
                }
                path.push(solvable);
                if plan.complete(&task) {
                    if linearize_and_validate(&plan, &task).is_some() {
                        on_paths += path.len();
                        assert!(
                            path.iter().all(|&s| s),
                            "an ancestor of a valid plan compiles to an unsolvable task"
                        );
                    }
                    continue;
                }
                if plan.num_steps() > 5 {
                    continue;
                }
                for child in planner.refinements(&plan, &order) {
                    stack.push((child, depth + 1));
                }
            }
        }
        eprintln!(
            "compiled h^2 test: {plans} plans, {unsolvable} compiled-unsolvable, {dead} called dead \
             ({beyond} alive to LMCUTR), {on_paths} ancestors of valid plans checked"
        );
        assert!(dead > 0 && beyond > 0 && on_paths > 0);
    }

    /// Optimal search with the test (pop and generation modes) returns the
    /// same cost as a complete state-space search on random tasks.
    #[test]
    fn search_with_dead_h2_keeps_optimal_costs() {
        let mut seed = 4_242u64;
        let mut random = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed >> 33
        };
        let (mut solved, mut pruned) = (0, 0);
        for case in 0..300 {
            let task = random_task(&mut random);
            let optimum = exact(&task);
            for mode in [Mode::Pop, Mode::Gen] {
                let params = Parameters {
                    heuristic: Heuristic::parse("LMCUTR/MAXG/LIFO").unwrap(),
                    flaw_orders: vec![FlawSelectionOrder::parse("DEND-LC").unwrap()],
                    search_limits: vec![20_000],
                    prune: crate::pruning::PruneOptions {
                        threats: true,
                        ..Default::default()
                    },
                    ..Parameters::default()
                };
                let mut planner = Planner::new(&task).with_pruning_params(&params);
                planner.dead_h2 = Some(DeadH2::new(&task, mode, usize::MAX));
                let (outcome, _) = planner.solve(&params, None);
                pruned += planner.dead_h2.as_ref().unwrap().dead.get();
                match outcome {
                    Outcome::Solved(solution) => {
                        solved += 1;
                        assert_eq!(
                            Some(solution.operators.len()),
                            optimum,
                            "case {case} {mode:?}"
                        );
                    }
                    Outcome::NoSolution => {
                        assert_eq!(optimum, None, "case {case} {mode:?}: false dead end")
                    }
                    Outcome::LimitReached => {}
                }
            }
        }
        eprintln!("dead-h2 search test: {solved} solved, {pruned} plans pruned");
        assert!(solved > 100 && pruned > 0);
    }
}
