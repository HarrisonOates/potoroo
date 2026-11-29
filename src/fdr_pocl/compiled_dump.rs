//! Diagnostic: writes popped partial plans as classical SAS+ tasks
//! (`POTOROO_DUMPSAS=DIR,F,K`: every K-th expanded plan whose primary rank is
//! at least F), so that state-based heuristics can be measured on them with
//! Fast Downward. Search is unchanged.
//!
//! The encoding is Bercher, Geier & Biundo (KI 2013), Section 4, with causal
//! links compiled away by one guard variable per link (their counter, which
//! never exceeds 1 for a single link):
//!
//! * per committed step `s` a variable `done_s` (0 → 1) and a copy of its
//!   operator, cost 0, that sets it and requires `done_t = 1` for every step
//!   `t` necessarily before `s`; every `done_s = 1` is a goal;
//! * per link `p --(X = v)--> c` a variable `guard_l`, 1 initially when `p` is
//!   the initial state, set by `p`'s copy and cleared by `c`'s copy; every
//!   other operator (original or committed copy) with an unconditional
//!   effect that threatens the link (any write of `X` with positive threats,
//!   else a write of another value) requires `guard_l = 0`.
//!
//! Every completion of the plan is a plan of this task whose cost is the cost
//! of the steps the completion adds, so its optimal cost is a lower bound on
//! the plan's remaining cost (ignoring e-deletion threats and suppressed
//! conditional effects only drops constraints).

use std::fmt::Write as _;
use std::io::Write as _;

use super::*;

pub(super) struct Dump {
    dir: String,
    min_f: f32,
    every: usize,
    seen: usize,
}

impl Dump {
    pub(super) fn from_env() -> Option<Dump> {
        let spec = std::env::var("POTOROO_DUMPSAS").ok()?;
        let mut parts = spec.split(',');
        let dir = parts.next()?.to_string();
        let min_f = parts.next().and_then(|v| v.parse().ok()).unwrap_or(0.0);
        let every = parts
            .next()
            .and_then(|v| v.parse().ok())
            .unwrap_or(1)
            .max(1);
        std::fs::create_dir_all(&dir).ok()?;
        Some(Dump {
            dir,
            min_f,
            every,
            seen: 0,
        })
    }

    pub(super) fn visit(&mut self, task: &Task, plan: &PartialPlan, f: RankTerm, visited: usize) {
        let RankTerm::Score(f) = f else { return };
        if f < self.min_f {
            return;
        }
        self.seen += 1;
        if !(self.seen - 1).is_multiple_of(self.every) || !task.axioms.is_empty() {
            return;
        }
        let path = format!(
            "{}/n{:07}-i{}-g{}-f{}.sas",
            self.dir, visited, plan.id, plan.cost, f
        );
        let _ = std::fs::write(path, encode(task, plan));
        let path = format!(
            "{}/n{:07}-i{}-g{}-f{}.json",
            self.dir, visited, plan.id, plan.cost, f
        );
        let _ = std::fs::write(path, describe(task, plan));
        if let Some(relaxed) = encode_lmcutr(task, plan) {
            let path = format!(
                "{}/n{:07}-i{}-g{}-f{}.lmcutr",
                self.dir, visited, plan.id, plan.cost, f
            );
            let _ = std::fs::write(path, relaxed);
        }
    }
}

impl Dump {
    /// The returned plan, whose encoding must be solvable at cost 0.
    pub(super) fn solution(&self, task: &Task, plan: &PartialPlan) {
        let path = format!("{}/solution-g{}-f{}.sas", self.dir, plan.cost, plan.cost);
        let _ = std::fs::write(path, encode(task, plan));
        let path = format!("{}/solution-g{}-f{}.json", self.dir, plan.cost, plan.cost);
        let _ = std::fs::write(path, describe(task, plan));
    }
}

/// Diagnostic lineage of a search (`POTOROO_LINEAGE=FILE`): one line
/// `c PARENT CHILD` per queued child, `p ID VISITED F G` per expanded plan
/// and `s ID G` for the returned solution. With `POTOROO_DUMPIDS=IDS,DIR`,
/// every expanded plan whose id is listed (whitespace-separated) in `IDS` is
/// written to `DIR` (encoding and description) when popped, and `DIR/task.sas`
/// holds the task itself. Search is unchanged and deterministic, so a second
/// run reproduces the ids of the first.
pub(super) struct Lineage {
    out: Option<std::io::BufWriter<std::fs::File>>,
    ids: std::collections::HashSet<usize>,
    dir: String,
    /// `POTOROO_LINEAGE_SIG=1`: append two plan signatures to each `p` line
    /// (see [`signatures`]).
    sig: bool,
}

/// Two id-free signatures of a plan, for counting duplicate-like plans in a
/// layer: (a) the multiset of committed operators; (b) that plus the
/// multisets of links `(producer op, consumer op, fact)` and open conditions
/// `(consumer op, fact)`, with init and goal as their own labels. Equal (b)
/// means the plans differ at most in step identities and orderings.
fn signatures(plan: &PartialPlan) -> (u64, u64) {
    use std::hash::{Hash, Hasher};
    let op_of = |id: usize| -> usize {
        if id == INIT_ID {
            usize::MAX - 1
        } else if id == GOAL_ID {
            usize::MAX
        } else {
            plan.steps()
                .find(|s| s.id == id)
                .map_or(usize::MAX - 2, |s| s.operator)
        }
    };
    let mut ops: Vec<usize> = plan.steps().map(|s| s.operator).collect();
    ops.sort_unstable();
    let mut h = std::collections::hash_map::DefaultHasher::new();
    ops.hash(&mut h);
    let a = h.finish();
    let mut links: Vec<(usize, usize, usize, usize)> = plan
        .links()
        .map(|l| {
            (
                op_of(l.producer),
                op_of(l.consumer),
                l.condition.variable,
                l.condition.value,
            )
        })
        .collect();
    links.sort_unstable();
    let mut open: Vec<(usize, usize, usize)> = plan
        .open_conditions()
        .map(|o| (op_of(o.consumer), o.condition.variable, o.condition.value))
        .collect();
    open.sort_unstable();
    let mut h = std::collections::hash_map::DefaultHasher::new();
    ops.hash(&mut h);
    links.hash(&mut h);
    open.hash(&mut h);
    (a, h.finish())
}

impl Lineage {
    pub(super) fn from_env(task: &Task) -> Option<Lineage> {
        let out = std::env::var("POTOROO_LINEAGE")
            .ok()
            .and_then(|path| std::fs::File::create(path).ok())
            .map(std::io::BufWriter::new);
        let mut ids = std::collections::HashSet::new();
        let mut dir = String::new();
        if let Ok(spec) = std::env::var("POTOROO_DUMPIDS") {
            let (file, d) = spec.split_once(',')?;
            dir = d.to_string();
            std::fs::create_dir_all(&dir).ok()?;
            ids = std::fs::read_to_string(file)
                .ok()?
                .split_whitespace()
                .filter_map(|v| v.parse().ok())
                .collect();
            let _ = std::fs::write(format!("{dir}/task.sas"), encode_task(task));
        }
        let sig = std::env::var("POTOROO_LINEAGE_SIG").is_ok_and(|v| v == "1");
        (out.is_some() || !dir.is_empty()).then_some(Lineage { out, ids, dir, sig })
    }

    pub(super) fn child(&mut self, parent: usize, child: usize) {
        if let Some(out) = self.out.as_mut() {
            let _ = writeln!(out, "c {parent} {child}");
        }
    }

    pub(super) fn popped(&mut self, task: &Task, plan: &PartialPlan, f: RankTerm, visited: usize) {
        let f = match f {
            RankTerm::Score(f) => f,
            _ => f32::INFINITY,
        };
        if let Some(out) = self.out.as_mut() {
            if self.sig {
                let (a, b) = signatures(plan);
                let _ = writeln!(
                    out,
                    "p {} {visited} {f} {} {a:016x} {b:016x}",
                    plan.id, plan.cost
                );
            } else {
                let _ = writeln!(out, "p {} {visited} {f} {}", plan.id, plan.cost);
            }
        }
        if self.ids.contains(&plan.id) {
            let base = format!("{}/i{}-g{}-f{}", self.dir, plan.id, plan.cost, f);
            let _ = std::fs::write(format!("{base}.sas"), encode(task, plan));
            let _ = std::fs::write(format!("{base}.json"), describe(task, plan));
        }
    }

    /// A plan the dead-plan test (shadow mode) calls dead.
    pub(super) fn flag(&mut self, id: usize) {
        if let Some(out) = self.out.as_mut() {
            let _ = writeln!(out, "d {id}");
        }
    }

    pub(super) fn solution(&mut self, task: &Task, plan: &PartialPlan) {
        if let Some(out) = self.out.as_mut() {
            let _ = writeln!(out, "s {} {}", plan.id, plan.cost);
            let _ = out.flush();
        }
        if !self.dir.is_empty() {
            let _ = std::fs::write(format!("{}/solution.json", self.dir), describe(task, plan));
            let _ = std::fs::write(format!("{}/solution.sas", self.dir), encode(task, plan));
        }
    }
}

impl Drop for Lineage {
    fn drop(&mut self) {
        if let Some(out) = self.out.as_mut() {
            let _ = out.flush();
        }
    }
}

/// The task itself, in the same format (no steps, no links).
fn encode_task(task: &Task) -> String {
    let mut plan = PartialPlan::initial(task);
    plan.open_conditions = None;
    plan.num_open_conditions = 0;
    encode(task, &plan)
}

/// The plan's parts as JSON: steps `[id, operator]`, links `[producer,
/// consumer, variable, value]` in index order (init 0, goal -1), necessary
/// orderings `[before, after]` between steps (the whole closure), open
/// conditions `[consumer, variable, value]`, threats `[step, effect, link]`.
pub(super) fn describe(_task: &Task, plan: &PartialPlan) -> String {
    let end = |id: usize| if id == GOAL_ID { -1 } else { id as i64 };
    let mut steps: Vec<Step> = plan.steps().copied().collect();
    steps.sort_by_key(|s| s.id);
    let mut links: Vec<CausalLink> = plan.links().copied().collect();
    links.reverse();
    let sep = |i: usize| if i > 0 { ", " } else { "" };
    let mut out = String::new();
    let _ = write!(
        out,
        "{{\"id\": {}, \"g\": {}, \"positive_threats\": {}, \"suppressed\": {}, \"steps\": [",
        plan.id,
        plan.cost,
        plan.positive_threats,
        plan.suppressed.len()
    );
    for (i, s) in steps.iter().enumerate() {
        let _ = write!(out, "{}[{}, {}]", sep(i), s.id, s.operator);
    }
    out.push_str("], \"links\": [");
    for (i, l) in links.iter().enumerate() {
        let _ = write!(
            out,
            "{}[{}, {}, {}, {}]",
            sep(i),
            end(l.producer),
            end(l.consumer),
            l.condition.variable,
            l.condition.value
        );
    }
    out.push_str("], \"order\": [");
    let mut n = 0;
    for a in &steps {
        for b in &steps {
            if is_ordered_before(&plan.orderings, a.id, b.id) {
                let _ = write!(out, "{}[{}, {}]", sep(n), a.id, b.id);
                n += 1;
            }
        }
    }
    out.push_str("], \"open\": [");
    for (i, o) in plan.open_conditions().enumerate() {
        let _ = write!(
            out,
            "{}[{}, {}, {}]",
            sep(i),
            end(o.consumer),
            o.condition.variable,
            o.condition.value
        );
    }
    out.push_str("], \"threats\": [");
    for (i, t) in plan.threats.iter().enumerate() {
        let effect = if t.effect == NO_EFFECT {
            -1
        } else {
            t.effect as i64
        };
        let _ = write!(out, "{}[{}, {}, {}]", sep(i), t.step, effect, t.link);
    }
    out.push_str("]}");
    out
}

/// The task `LMCUTR` relaxes, as SAS+: every committed operator costs 0 and
/// the goal is the open conditions (no orderings, links or done flags).
/// Open conditions may need different values of one variable, so each is
/// a flag set by a free action requiring it (same relaxation).
fn encode_lmcutr(task: &Task, plan: &PartialPlan) -> Option<String> {
    let mut goals: Vec<Fact> = plan.open_conditions().map(|o| o.condition).collect();
    goals.sort_unstable();
    goals.dedup();
    let n = task.variables.len();
    let free: std::collections::HashSet<usize> = plan.steps().map(|s| s.operator).collect();
    let mut out = String::new();
    out.push_str("begin_version\n3\nend_version\nbegin_metric\n1\nend_metric\n");
    let _ = writeln!(out, "{}", n + goals.len());
    for (i, var) in task.variables.iter().enumerate() {
        let _ = writeln!(out, "begin_variable\nv{i}\n-1\n{}", var.values.len());
        for value in &var.values {
            let _ = writeln!(out, "{value}");
        }
        out.push_str("end_variable\n");
    }
    for i in 0..goals.len() {
        let _ = writeln!(
            out,
            "begin_variable\nopen{i}\n-1\n2\nAtom no-{i}()\nAtom yes-{i}()\nend_variable"
        );
    }
    out.push_str("0\nbegin_state\n");
    for &v in &task.initial {
        let _ = writeln!(out, "{v}");
    }
    for _ in &goals {
        out.push_str("0\n");
    }
    let _ = writeln!(out, "end_state\nbegin_goal\n{}", goals.len());
    for i in 0..goals.len() {
        let _ = writeln!(out, "{} 1", n + i);
    }
    let _ = writeln!(out, "end_goal\n{}", task.operators.len() + goals.len());
    for (i, g) in goals.iter().enumerate() {
        let _ = writeln!(
            out,
            "begin_operator\nreach-open-{i}\n1\n{} {}\n1\n0 {} 0 1\n0\nend_operator",
            g.variable,
            g.value,
            n + i
        );
    }
    for (o, op) in task.operators.iter().enumerate() {
        let _ = writeln!(out, "begin_operator\n{}\n{}", op.name, op.prevail.len());
        for p in &op.prevail {
            let _ = writeln!(out, "{} {}", p.variable, p.value);
        }
        let _ = writeln!(out, "{}", op.effects.len());
        for e in &op.effects {
            let pre = e.pre.map_or(-1, |p| p as i64);
            let _ = writeln!(out, "0 {} {} {}", e.variable, pre, e.post);
        }
        let _ = writeln!(
            out,
            "{}\nend_operator",
            if free.contains(&o) { 0 } else { op.cost }
        );
    }
    out.push_str("0\n");
    Some(out)
}

/// The encoded task in Fast Downward's SAS+ format (version 3).
pub(super) fn encode(task: &Task, plan: &PartialPlan) -> String {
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
    let mut out = String::new();
    out.push_str("begin_version\n3\nend_version\nbegin_metric\n1\nend_metric\n");
    let _ = writeln!(out, "{}", n + steps.len() + links.len());
    for (i, var) in task.variables.iter().enumerate() {
        let _ = writeln!(out, "begin_variable\nv{i}\n-1\n{}", var.values.len());
        for value in &var.values {
            let _ = writeln!(out, "{value}");
        }
        out.push_str("end_variable\n");
    }
    for s in &steps {
        let _ = writeln!(
            out,
            "begin_variable\ndone{}\n-1\n2\nAtom todo-{0}()\nAtom done-{0}()\nend_variable",
            s.id
        );
    }
    for l in 0..links.len() {
        let _ = writeln!(
            out,
            "begin_variable\nguard{l}\n-1\n2\nAtom free-{l}()\nAtom held-{l}()\nend_variable"
        );
    }
    out.push_str("0\nbegin_state\n");
    for &v in &task.initial {
        let _ = writeln!(out, "{v}");
    }
    for _ in &steps {
        out.push_str("0\n");
    }
    for link in &links {
        let _ = writeln!(out, "{}", u8::from(link.producer == INIT_ID));
    }
    out.push_str("end_state\nbegin_goal\n");
    let _ = writeln!(out, "{}", task.goals.len() + steps.len());
    for g in &task.goals {
        let _ = writeln!(out, "{} {}", g.variable, g.value);
    }
    for i in 0..steps.len() {
        let _ = writeln!(out, "{} 1", done(i));
    }
    out.push_str("end_goal\n");
    let _ = writeln!(out, "{}", task.operators.len() + steps.len());
    let write_op = |out: &mut String,
                    name: &str,
                    op: &crate::fdr::Operator,
                    mut prevail: Vec<Fact>,
                    extra: Vec<(usize, usize, usize)>,
                    cost: usize| {
        prevail.extend_from_slice(&op.prevail);
        prevail.sort_unstable();
        prevail.dedup();
        let _ = writeln!(out, "begin_operator\n{name}\n{}", prevail.len());
        for p in &prevail {
            let _ = writeln!(out, "{} {}", p.variable, p.value);
        }
        let _ = writeln!(out, "{}", op.effects.len() + extra.len());
        for e in &op.effects {
            let _ = write!(out, "{}", e.conditions.len());
            for c in &e.conditions {
                let _ = write!(out, " {} {}", c.variable, c.value);
            }
            let pre = e.pre.map_or(-1, |p| p as i64);
            let _ = writeln!(out, " {} {} {}", e.variable, pre, e.post);
        }
        for (var, pre, post) in extra {
            let _ = writeln!(out, "0 {var} {pre} {post}");
        }
        let _ = writeln!(out, "{cost}\nend_operator");
    };
    for op in &task.operators {
        let guards: Vec<Fact> = links
            .iter()
            .enumerate()
            .filter(|(_, link)| threatens(op, link))
            .map(|(l, _)| Fact::new(guard(l), 0))
            .collect();
        write_op(&mut out, &op.name, op, guards, Vec::new(), op.cost);
    }
    for (i, s) in steps.iter().enumerate() {
        let op = &task.operators[s.operator];
        let mut prevail: Vec<Fact> = steps
            .iter()
            .enumerate()
            .filter(|(_, t)| is_ordered_before(&plan.orderings, t.id, s.id))
            .map(|(j, _)| Fact::new(done(j), 1))
            .collect();
        let mut extra = vec![(done(i), 0, 1)];
        for (l, link) in links.iter().enumerate() {
            if link.producer == s.id {
                extra.push((guard(l), 0, 1));
            } else if link.consumer == s.id {
                extra.push((guard(l), 1, 0));
            } else if threatens(op, link) {
                prevail.push(Fact::new(guard(l), 0));
            }
        }
        let name = format!("committed-{} {}", s.id, op.name);
        write_op(&mut out, &name, op, prevail, extra, 0);
    }
    out.push_str("0\n");
    out
}
