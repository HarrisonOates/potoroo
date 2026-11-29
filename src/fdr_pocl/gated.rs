//! Guarded relaxed reachability: a dead-plan test from the Bercher, Geier &
//! Biundo (KI 2013) compilation with causal links compiled away
//! (`POTOROO_GATED=1`, off by default).
//!
//! The compiled task of a plan has, per committed step `s`, a copy of its
//! operator that runs once (a flag `done_s`), after the copies of every step
//! necessarily before it; every `done_s` is a goal. A causal link `p --(X =
//! v)--> c` is a guard that `p` raises and `c` lowers, and every other
//! operator that threatens the link requires it lowered. Every completion of
//! the plan is a plan of the compiled task (Prop. 1 there), so a plan whose
//! compiled task is unsolvable has no completion.
//!
//! This module decides relaxed (delete-free) solvability of that task. Under
//! delete relaxation a guard that starts lowered stays usable, so only links
//! from the initial state constrain anything: their guard starts raised and
//! is lowered only by the consumer's copy. In the relaxed task, then:
//!
//! * an operator is applicable once its preconditions are reached and, for
//!   every link `init --(X = v)--> c` it threatens, `done_c` is reached
//!   (never, when `c` is the goal);
//! * the copy of committed step `s` is applicable once its operator's
//!   preconditions, `done_t` for every `t` necessarily before `s`, and the
//!   same guard condition for the initial links it threatens but does not
//!   consume are reached; it reaches its effects and `done_s`.
//!
//! The plan is dead when an open condition or some `done_s` is unreached.
//! A step *threatens* a link when an (unconditional) effect assigns the
//! link's variable another value, or any value under positive threats, as
//! the planner's own threat test does; anything else is left unconstrained,
//! which only weakens the test.
//!
//! Admissibility: the compiled task is a relaxation of the plan's
//! completions, and delete relaxation a relaxation of the compiled task, so
//! a `dead` verdict is never wrong; the test prunes nothing else.

use super::*;

pub(super) struct Gated {
    offsets: Vec<usize>,
    num_facts: usize,
    /// Operator preconditions (fact indices).
    pre: Vec<Vec<u32>>,
    /// Operator effects (fact indices).
    eff: Vec<Vec<u32>>,
    /// Fact -> operators requiring it.
    users: Vec<Vec<u32>>,
    /// Variable -> `(operator, value written)`.
    writers: Vec<Vec<(u32, u32)>>,
    initial: Vec<u32>,
    pub(super) checks: Cell<u64>,
    pub(super) dead: Cell<u64>,
    scratch: std::cell::RefCell<Scratch>,
}

#[derive(Default)]
struct Scratch {
    count: Vec<u32>,
    reached: Vec<bool>,
    queue: Vec<u32>,
    /// Per operator: index into `copies_of` + 1, or 0.
    has_copy: Vec<u32>,
    target: Vec<bool>,
}

impl Gated {
    /// `None` when the task has axioms or conditional effects.
    pub(super) fn new(task: &Task) -> Option<Gated> {
        if !task.axioms.is_empty()
            || task
                .operators
                .iter()
                .any(|o| o.effects.iter().any(|e| !e.conditions.is_empty()))
        {
            return None;
        }
        let mut offsets = Vec::with_capacity(task.variables.len());
        let mut num_facts = 0;
        for v in &task.variables {
            offsets.push(num_facts);
            num_facts += v.values.len();
        }
        let enc = |f: Fact| (offsets[f.variable] + f.value) as u32;
        let mut pre = Vec::with_capacity(task.operators.len());
        let mut eff = Vec::with_capacity(task.operators.len());
        let mut users = vec![Vec::new(); num_facts];
        let mut writers = vec![Vec::new(); task.variables.len()];
        for (o, op) in task.operators.iter().enumerate() {
            let p: Vec<u32> = op.preconditions().into_iter().map(enc).collect();
            for &f in &p {
                users[f as usize].push(o as u32);
            }
            pre.push(p);
            eff.push(op.effects.iter().map(|e| enc(e.assignment())).collect());
            for e in &op.effects {
                writers[e.variable].push((o as u32, e.post as u32));
            }
        }
        let initial = task
            .initial
            .iter()
            .enumerate()
            .map(|(v, &x)| (offsets[v] + x) as u32)
            .collect();
        Some(Gated {
            offsets,
            num_facts,
            pre,
            eff,
            users,
            writers,
            initial,
            checks: Cell::new(0),
            dead: Cell::new(0),
            scratch: Default::default(),
        })
    }

    /// Whether `plan`'s compiled task is relaxed-unsolvable.
    pub(super) fn is_dead(&self, plan: &PartialPlan) -> bool {
        self.checks.set(self.checks.get() + 1);
        let dead = self.check(plan);
        if dead {
            self.dead.set(self.dead.get() + 1);
        }
        dead
    }

    fn check(&self, plan: &PartialPlan) -> bool {
        let steps: Vec<Step> = plan.steps().copied().collect();
        let k = steps.len();
        let num_ops = self.pre.len();
        let nf = self.num_facts;
        // Nodes: facts, then done flags. Actions: operators, then copies.
        let mut s = self.scratch.borrow_mut();
        let Scratch {
            count,
            reached,
            queue,
            has_copy,
            target,
        } = &mut *s;
        count.clear();
        count.extend(self.pre.iter().map(|p| p.len() as u32));
        count.extend(steps.iter().map(|st| self.pre[st.operator].len() as u32));
        reached.clear();
        reached.resize(nf + k, false);
        has_copy.clear();
        has_copy.resize(num_ops, 0);
        // copies per operator, chained through `next_copy`.
        let mut next_copy = vec![u32::MAX; k];
        for (i, st) in steps.iter().enumerate() {
            let head = has_copy[st.operator];
            next_copy[i] = if head == 0 { u32::MAX } else { head - 1 };
            has_copy[st.operator] = i as u32 + 1;
        }
        let index_of = |id: usize| steps.iter().position(|st| st.id == id);
        // Done flag -> actions waiting on it (operators < num_ops, copies after).
        let mut waiting: Vec<Vec<u32>> = vec![Vec::new(); k];
        for (i, st) in steps.iter().enumerate() {
            for (j, t) in steps.iter().enumerate() {
                if is_ordered_before(&plan.orderings, t.id, st.id) {
                    count[num_ops + i] += 1;
                    waiting[j].push((num_ops + i) as u32);
                }
            }
        }
        let positive = plan.positive_threats;
        for link in plan.links() {
            if link.producer != INIT_ID {
                continue;
            }
            let consumer = if link.consumer == GOAL_ID {
                None
            } else {
                index_of(link.consumer)
            };
            if link.consumer != GOAL_ID && consumer.is_none() {
                continue;
            }
            let (var, value) = (link.condition.variable, link.condition.value as u32);
            for &(o, post) in &self.writers[var] {
                if !positive && post == value {
                    continue;
                }
                // The operator as a new step, and every copy of it except
                // the consumer's.
                count[o as usize] += 1;
                if let Some(c) = consumer {
                    waiting[c].push(o);
                }
                let head = has_copy[o as usize];
                let mut copy = if head == 0 { u32::MAX } else { head - 1 };
                while copy != u32::MAX {
                    if Some(copy as usize) != consumer {
                        count[num_ops + copy as usize] += 1;
                        if let Some(c) = consumer {
                            waiting[c].push(num_ops as u32 + copy);
                        }
                    }
                    copy = next_copy[copy as usize];
                }
            }
        }
        // Targets: every done flag and every open condition; stop once all
        // are reached.
        let fact = |f: Fact| self.offsets[f.variable] + f.value;
        target.clear();
        target.resize(nf + k, false);
        let mut remaining = k;
        for i in 0..k {
            target[nf + i] = true;
        }
        for open in plan.open_conditions() {
            let f = fact(open.condition);
            if !target[f] {
                target[f] = true;
                remaining += 1;
            }
        }
        if remaining == 0 {
            return false;
        }
        queue.clear();
        let fire = |a: usize, reached: &mut Vec<bool>, queue: &mut Vec<u32>| {
            let (op, done) = if a < num_ops {
                (a, None)
            } else {
                (steps[a - num_ops].operator, Some(a - num_ops))
            };
            for &f in &self.eff[op] {
                if !reached[f as usize] {
                    reached[f as usize] = true;
                    queue.push(f);
                }
            }
            if let Some(i) = done {
                reached[nf + i] = true;
                queue.push((nf + i) as u32);
            }
        };
        for &f in &self.initial {
            reached[f as usize] = true;
            queue.push(f);
        }
        for (a, &c) in count[..num_ops + k].iter().enumerate() {
            if c == 0 {
                fire(a, reached, queue);
            }
        }
        while let Some(node) = queue.pop() {
            let node = node as usize;
            if target[node] {
                remaining -= 1;
                if remaining == 0 {
                    return false;
                }
            }
            if node < nf {
                for &o in &self.users[node] {
                    let o = o as usize;
                    count[o] -= 1;
                    if count[o] == 0 {
                        fire(o, reached, queue);
                    }
                    let head = has_copy[o];
                    let mut copy = if head == 0 { u32::MAX } else { head - 1 };
                    while copy != u32::MAX {
                        let a = num_ops + copy as usize;
                        count[a] -= 1;
                        if count[a] == 0 {
                            fire(a, reached, queue);
                        }
                        copy = next_copy[copy as usize];
                    }
                }
            } else {
                for &a in &waiting[node - nf] {
                    let a = a as usize;
                    count[a] -= 1;
                    if count[a] == 0 {
                        fire(a, reached, queue);
                    }
                }
            }
        }
        (0..k).any(|i| !reached[nf + i])
            || plan
                .open_conditions()
                .any(|open| !reached[fact(open.condition)])
    }
}

impl Drop for Gated {
    fn drop(&mut self) {
        if std::env::var_os("POTOROO_GATED_STATS").is_some() {
            eprintln!(
                "gated: {} checks, {} dead",
                self.checks.get(),
                self.dead.get()
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fdr::{Effect, Operator, Variable};

    /// Random three-variable tasks: walk the refinement tree, and for every
    /// plan the test calls dead, search its refinements (up to six more
    /// steps) for a valid completion. Finding one would make the test
    /// unsound. Also checks that dead verdicts occur at all.
    #[test]
    fn gated_dead_plans_have_no_completion() {
        let mut seed = 7_771u64;
        let mut random = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed >> 33
        };
        let order = Parameters::default().flaw_orders[0].clone();
        let (mut checked, mut dead_total, mut beyond) = (0usize, 0usize, 0usize);
        for case in 0..200 {
            let initial = (random() % 8) as usize;
            let goal = (random() % 8) as usize;
            let mut task = Task {
                variables: (0..3)
                    .map(|v| Variable {
                        name: format!("v{v}"),
                        values: vec!["off".into(), "on".into()],
                    })
                    .collect(),
                mutex_groups: vec![],
                initial: (0..3).map(|v| (initial >> v) & 1).collect(),
                goals: (0..3)
                    .filter(|_| random() % 3 != 0)
                    .map(|v| Fact::new(v, (goal >> v) & 1))
                    .collect(),
                axioms: vec![],
                operators: vec![],
            };
            for op in 0..5 {
                let mask = (random() % 8) as usize;
                let values = (random() % 8) as usize;
                let variable = (random() % 3) as usize;
                let mut effects = vec![Effect {
                    conditions: vec![],
                    variable,
                    pre: if random() % 2 == 0 {
                        Some((random() % 2) as usize)
                    } else {
                        None
                    },
                    post: (random() % 2) as usize,
                }];
                if random() % 2 == 0 {
                    let other = (variable + 1 + (random() % 2) as usize) % 3;
                    effects.push(Effect {
                        conditions: vec![],
                        variable: other,
                        pre: None,
                        post: (random() % 2) as usize,
                    });
                }
                task.operators.push(Operator {
                    name: format!("a{op}"),
                    prevail: (0..3)
                        .filter(|v| {
                            mask & (1 << v) != 0 && !effects.iter().any(|e| e.variable == *v)
                        })
                        .map(|v| Fact::new(v, (values >> v) & 1))
                        .collect(),
                    effects,
                    cost: 1,
                });
            }
            let planner = Planner::new(&task);
            let gated = Gated::new(&task).unwrap();
            let mut frontier = vec![PartialPlan::initial(&task)];
            let mut seen = 0;
            while let Some(plan) = frontier.pop() {
                seen += 1;
                if seen > 400 || plan.num_steps() > 5 {
                    continue;
                }
                checked += 1;
                if gated.is_dead(&plan) {
                    dead_total += 1;
                    // Dead here but not to plain LMCUTR.
                    beyond += usize::from(planner.lmcut_estimate(&plan, true).is_some());
                    // Bounded exhaustive search below the plan.
                    let limit = plan.num_steps() + 6;
                    let mut stack = vec![plan.clone()];
                    let mut budget = 20_000;
                    while let Some(p) = stack.pop() {
                        budget -= 1;
                        if budget == 0 {
                            break;
                        }
                        if p.complete(&task) {
                            assert!(
                                linearize_and_validate(&p, &task).is_none(),
                                "case {case}: a plan called dead has a completion"
                            );
                            continue;
                        }
                        if p.num_steps() > limit {
                            continue;
                        }
                        stack.extend(planner.refinements(&p, &order));
                    }
                    continue;
                }
                if !plan.complete(&task) {
                    frontier.extend(planner.refinements(&plan, &order));
                }
            }
        }
        eprintln!("gated test: {checked} plans checked, {dead_total} dead, {beyond} of them alive to LMCUTR");
        assert!(beyond > 0);
    }
}
