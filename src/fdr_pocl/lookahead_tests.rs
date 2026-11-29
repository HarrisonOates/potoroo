//! Soundness tests of the free-task lookahead (`lookahead.rs`).

use super::*;
use crate::fdr::{Effect, Operator, Variable};
use crate::heuristics::{FlawSelectionOrder, Heuristic};

fn rng(seed: u64) -> impl FnMut() -> u64 {
    let mut seed = seed;
    move || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed >> 33
    }
}

/// A random task over four variables of two or three values and seven
/// operators of cost 1-3 with one or two unconditional effects.
fn random_task(random: &mut impl FnMut() -> u64) -> Task {
    let sizes: Vec<usize> = (0..4).map(|_| 2 + (random() % 2) as usize).collect();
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
            task.goals.push(Fact::new(v, (random() as usize) % size));
        }
    }
    for op in 0..7 {
        let variable = (random() % 4) as usize;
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
            let other = (variable + 1 + (random() % 3) as usize) % 4;
            effects.push(Effect {
                conditions: vec![],
                variable: other,
                pre: None,
                post: (random() as usize) % sizes[other],
            });
        }
        let mut prevail = Vec::new();
        for (v, &size) in sizes.iter().enumerate() {
            if random().is_multiple_of(3) && !effects.iter().any(|e| e.variable == v) {
                prevail.push(Fact::new(v, (random() as usize) % size));
            }
        }
        task.operators.push(Operator {
            name: format!("a{op}"),
            prevail,
            effects,
            cost: 1 + (random() % 3) as usize,
        });
    }
    task
}

/// Dijkstra on the task with the operators in `free` at cost 0.
fn optimum(task: &Task, free: &[usize]) -> Option<usize> {
    let goal = |s: &Vec<usize>| task.goals.iter().all(|g| s[g.variable] == g.value);
    let mut dist = HashMap::new();
    let mut heap = BinaryHeap::new();
    dist.insert(task.initial.clone(), 0usize);
    heap.push((std::cmp::Reverse(0usize), task.initial.clone()));
    while let Some((std::cmp::Reverse(d), s)) = heap.pop() {
        if dist[&s] < d {
            continue;
        }
        if goal(&s) {
            return Some(d);
        }
        for (o, op) in task.operators.iter().enumerate() {
            if !op.preconditions().iter().all(|f| s[f.variable] == f.value) {
                continue;
            }
            let mut next = s.clone();
            for e in &op.effects {
                next[e.variable] = e.post;
            }
            let nd = d + if free.contains(&o) { 0 } else { op.cost };
            if dist.get(&next).is_none_or(|&old| nd < old) {
                dist.insert(next.clone(), nd);
                heap.push((std::cmp::Reverse(nd), next));
            }
        }
    }
    None
}

/// The bound never exceeds the free task's optimum, for any budget and
/// target, and calls only unsolvable free tasks unsolvable.
#[test]
fn lookahead_bound_is_at_most_the_free_task_optimum() {
    let mut random = rng(77);
    let (mut cases, mut positive, mut above_lmcut) = (0, 0, 0);
    for _ in 0..400 {
        let task = random_task(&mut random);
        let lmcut = crate::lmcut_fdr::FdrLmCut::new(&task, ActionCost::Task).unwrap();
        for budget in [1, 3, 20, 1_000_000] {
            let lookahead = Lookahead::new(&task, budget).unwrap();
            for _ in 0..4 {
                let free: Vec<usize> = (0..7).filter(|_| random().is_multiple_of(3)).collect();
                let target = (random() % 8) as u32;
                let exact = optimum(&task, &free);
                let bound = lookahead.bound(&task, &lmcut, &free, target);
                cases += 1;
                match (bound, exact) {
                    (None, e) => assert_eq!(e, None, "{free:?} budget {budget}"),
                    (Some(b), Some(e)) => {
                        assert!(
                            b as usize <= e,
                            "bound {b} > optimum {e}, {free:?} budget {budget}"
                        );
                        positive += usize::from(b > 0);
                        let root = lmcut
                            .evaluate_state(&task.initial, &free, &task.goals)
                            .unwrap_or(0);
                        above_lmcut += usize::from(b > root);
                        if budget == 1_000_000 && b as usize != e {
                            assert!(
                                b > target,
                                "an unbounded search stops early only above the target"
                            );
                        }
                    }
                    (Some(_), None) => {}
                }
            }
        }
    }
    eprintln!(
        "lookahead bound test: {cases} cases, {positive} positive, {above_lmcut} above root LM-cut"
    );
    assert!(positive > 100 && above_lmcut > 10);
}

/// Search with the lookahead returns the optimum and no false dead ends.
#[test]
fn search_with_lookahead_keeps_optimal_costs() {
    let mut random = rng(4_243);
    let (mut solved, mut raised) = (0, 0);
    for case in 0..300 {
        let task = random_task(&mut random);
        let opt = optimum(&task, &[]);
        for budget in [2, 50] {
            let params = Parameters {
                heuristic: Heuristic::parse("LMCUTR/MAXG/LIFO").unwrap(),
                flaw_orders: vec![FlawSelectionOrder::parse("DEND-LC").unwrap()],
                // Some random tasks make the base planner grow plans without
                // end (case 179 runs over 300 s with no lookahead at all).
                search_limits: vec![3_000],
                prune: crate::pruning::PruneOptions {
                    threats: true,
                    ..Default::default()
                },
                ..Parameters::default()
            };
            let mut planner = Planner::new(&task).with_pruning_params(&params);
            planner.lookahead = Lookahead::new(&task, budget);
            let (outcome, _) = planner.solve(&params, None);
            raised += planner
                .lookahead
                .as_ref()
                .map_or(0, |l| l.stats.borrow().raised);
            match outcome {
                Outcome::Solved(solution) => {
                    solved += 1;
                    let cost: usize = solution
                        .operators
                        .iter()
                        .map(|&o| task.operators[o].cost)
                        .sum();
                    assert_eq!(Some(cost), opt, "case {case} budget {budget}");
                }
                Outcome::NoSolution => {
                    assert_eq!(opt, None, "case {case} budget {budget}: false dead end")
                }
                Outcome::LimitReached => {}
            }
        }
    }
    eprintln!("lookahead search test: {solved} solved, {raised} plans raised");
    assert!(solved > 200 && raised > 0);
}
