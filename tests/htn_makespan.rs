#![cfg(feature = "htn")]
use potoroo::htn::{
    makespan::{validate_schedule, CriticalPathTdg},
    *,
};

fn action(pre: &[usize], add: &[usize], delete: &[usize]) -> Action {
    Action {
        cost: 1,
        preconditions: pre.into(),
        add: add.into(),
        delete: delete.into(),
    }
}
fn method(task: usize, subtasks: &[usize], orderings: &[(usize, usize)]) -> Method {
    Method {
        name: format!("m{task}"),
        task,
        subtasks: subtasks.into(),
        orderings: orderings.into(),
    }
}
fn problem(
    actions: Vec<Action>,
    compounds: usize,
    methods: Vec<Method>,
    initial: Vec<usize>,
    goal: Vec<usize>,
) -> Problem {
    let n = actions.len();
    Problem::new(
        (0..3).map(|i| format!("f{i}")).collect(),
        actions,
        (0..n + compounds)
            .map(|i| Task {
                name: format!("t{i}"),
                primitive: i < n,
            })
            .collect(),
        methods,
        initial,
        goal,
        n + compounds - 1,
    )
    .unwrap()
}
fn solve(p: &Problem) -> Solution {
    let mut solution: Option<Solution> = None;
    for (prune, causal) in [(false, false), (true, false), (true, true)] {
        let r = search(
            p,
            &Config {
                strategy: SearchStrategy::Makespan,
                causal_makespan_bound: causal,
                prune_missing_support: prune,
                node_limit: Some(100000),
                ..Config::default()
            },
        )
        .unwrap();
        match r.outcome {
            Outcome::Solved(s) => {
                if let Some(previous) = &solution {
                    assert_eq!(
                        s.schedule.as_ref().unwrap().makespan,
                        previous.schedule.as_ref().unwrap().makespan
                    );
                }
                solution = Some(s);
            }
            other => panic!("causal={causal}: {other:?}"),
        }
    }
    solution.unwrap()
}

#[test]
fn chooses_parallel_method_even_with_more_actions() {
    let p = problem(
        vec![action(&[], &[], &[])],
        1,
        vec![method(1, &[0, 0], &[(0, 1)]), method(1, &[0, 0, 0], &[])],
        vec![],
        vec![],
    );
    let s = solve(&p);
    assert_eq!(s.cost, 3);
    assert!(!s.cost_optimal);
    assert_eq!(s.schedule.as_ref().unwrap().makespan, 1);
    assert!(s.schedule.as_ref().unwrap().optimal);
    assert_eq!(CriticalPathTdg::new(&p).task_span(1), Some(1));
}
#[test]
fn recursive_exits_empty_methods_and_repeated_occurrences() {
    let p = problem(
        vec![action(&[], &[], &[])],
        3,
        vec![
            method(1, &[1], &[]),
            method(2, &[2], &[]),
            method(2, &[], &[]),
            method(3, &[3], &[]),
            method(3, &[0, 2, 0], &[(0, 1), (1, 2)]),
        ],
        vec![],
        vec![],
    );
    let cp = CriticalPathTdg::new(&p);
    assert_eq!(cp.task_span(1), None);
    assert_eq!(cp.task_span(2), Some(0));
    assert_eq!(cp.task_span(3), Some(2));
    assert_eq!(solve(&p).schedule.unwrap().makespan, 2);
}
#[test]
fn shared_achievers_do_not_force_last_achiever_serialization() {
    let p = problem(
        vec![action(&[], &[0], &[]), action(&[0], &[], &[])],
        1,
        vec![method(2, &[0, 0, 1], &[])],
        vec![],
        vec![],
    );
    assert_eq!(solve(&p).schedule.unwrap().makespan, 2);
}
#[test]
fn unused_conflicting_effects_do_not_require_pocl_separation() {
    let p = problem(
        vec![action(&[], &[0], &[]), action(&[], &[], &[0])],
        1,
        vec![method(2, &[0, 1], &[])],
        vec![],
        vec![],
    );
    let s = solve(&p);
    assert_eq!(s.schedule.as_ref().unwrap().makespan, 1);
    assert!(s.schedule.as_ref().unwrap().orderings.is_empty());
    assert_eq!(
        validate_schedule(&p, &s.certificate, s.schedule.as_ref().unwrap()).unwrap(),
        1
    );
}
#[test]
fn validator_rejects_removed_support_and_threat_protection() {
    let p = problem(
        vec![
            action(&[], &[0], &[]),
            action(&[0], &[], &[]),
            action(&[], &[], &[0]),
        ],
        1,
        vec![method(3, &[0, 1, 2], &[])],
        vec![],
        vec![],
    );
    let s = solve(&p);
    let mut bad = s.schedule.clone().unwrap();
    bad.links.clear();
    assert!(validate_schedule(&p, &s.certificate, &bad).is_err());
    let mut bad = s.schedule.unwrap();
    bad.orderings.clear();
    for (_, t) in &mut bad.starts {
        *t = 0;
    }
    bad.makespan = 1;
    assert!(validate_schedule(&p, &s.certificate, &bad).is_err());
}
#[test]
fn validator_checks_hierarchy_and_causal_preconditions() {
    for p in [
        problem(
            vec![action(&[], &[], &[])],
            1,
            vec![method(1, &[0, 0], &[(0, 1)])],
            vec![],
            vec![],
        ),
        problem(
            vec![action(&[], &[0], &[]), action(&[0], &[], &[])],
            1,
            vec![method(2, &[0, 1], &[])],
            vec![],
            vec![],
        ),
    ] {
        let s = solve(&p);
        let mut bad = s.schedule.unwrap();
        for (_, t) in &mut bad.starts {
            *t = 0;
        }
        bad.makespan = 1;
        assert!(validate_schedule(&p, &s.certificate, &bad).is_err());
    }
}

// Independent bounded POCL oracle: enumerate every assignment of n occurrences
// to n layers. All lower layers precede higher ones. This loses no achievable
// makespan: any valid POP can be augmented to its earliest layered ordering.
// Require a fixed producer protected from every delete, not action mutexes or
// simultaneous-state replay. Enumerating schedules avoids refinement/TDG code.
fn oracle(p: &Problem, m: &Method) -> Option<u64> {
    let n = m.subtasks.len();
    let mut best = None;
    for mut code in 0..n.pow(n as u32) {
        let mut times = vec![];
        for _ in 0..n {
            times.push((code % n) as i64);
            code /= n;
        }
        if m.orderings.iter().any(|&(a, b)| times[a] >= times[b]) {
            continue;
        }
        let mut valid = true;
        for consumer in 0..=n {
            let (at, pre) = if consumer == n {
                (n as i64, p.goal())
            } else {
                (
                    times[consumer],
                    p.actions()[m.subtasks[consumer]].preconditions.as_slice(),
                )
            };
            for fact in pre {
                let supported = (0..=n).any(|producer| {
                    let (pt, adds) = if producer == n {
                        (-1, p.initial())
                    } else {
                        (
                            times[producer],
                            p.actions()[m.subtasks[producer]].add.as_slice(),
                        )
                    };
                    pt < at
                        && adds.contains(fact)
                        && (0..n).all(|d| {
                            d == producer
                                || d == consumer
                                || !p.actions()[m.subtasks[d]].delete.contains(fact)
                                || times[d] < pt
                                || at < times[d]
                        })
                });
                if !supported {
                    valid = false;
                    break;
                }
            }
            if !valid {
                break;
            }
        }
        if valid {
            let span = (*times.iter().max().unwrap() + 1) as u64;
            best = Some(best.map_or(span, |b: u64| b.min(span)));
        }
    }
    best
}
#[test]
fn matches_exhaustive_pocl_oracle() {
    let mut seed = 88129u64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 32
    };
    for case in 0..120 {
        let mut actions = Vec::new();
        for _ in 0..4 {
            let pre = (0..3).filter(|_| draw() % 4 == 0).collect::<Vec<_>>();
            let add = (0..3).filter(|_| draw() % 4 == 0).collect::<Vec<_>>();
            let delete = (0..3)
                .filter(|f| !add.contains(f) && draw() % 4 == 0)
                .collect::<Vec<_>>();
            actions.push(action(&pre, &add, &delete));
        }
        let mut methods = Vec::new();
        for _ in 0..2 {
            let tasks = (0..4).map(|_| (draw() % 4) as usize).collect::<Vec<_>>();
            let mut edges = Vec::new();
            for a in 0..4 {
                for b in a + 1..4 {
                    if draw() % 4 == 0 {
                        edges.push((a, b));
                    }
                }
            }
            methods.push(method(4, &tasks, &edges));
        }
        let init = (0..3).filter(|_| draw() % 2 == 0).collect();
        let goals = (0..3).filter(|_| draw() % 4 == 0).collect();
        let p = problem(actions, 1, methods, init, goals);
        let expected = p.methods().iter().filter_map(|m| oracle(&p, m)).min();
        if let Some(optimum) = expected {
            assert!(CriticalPathTdg::new(&p).task_span(4).unwrap() <= optimum as u128);
        }
        // Wrap every primitive in its own compound. This preserves the exact
        // primitive networks checked by the oracle, while exercising future
        // supporter commitments across nested, unordered sibling subtrees.
        let mut nested_methods = (0..4).map(|a| method(4 + a, &[a], &[])).collect::<Vec<_>>();
        nested_methods.extend(p.methods().iter().map(|m| {
            method(
                8,
                &m.subtasks.iter().map(|t| t + 4).collect::<Vec<_>>(),
                &m.orderings,
            )
        }));
        let nested = problem(
            p.actions().to_vec(),
            5,
            nested_methods,
            p.initial().to_vec(),
            p.goal().to_vec(),
        );
        for p in [&p, &nested] {
            for flaws in [FlawSelection::Interleaved, FlawSelection::Focused] {
                for (tie, deferred, prune, causal) in [
                    (AStarTieBreak::Fifo, false, true, false),
                    (AStarTieBreak::Fifo, true, true, false),
                    (AStarTieBreak::Modification, false, true, false),
                    (AStarTieBreak::Modification, true, true, false),
                    (AStarTieBreak::Fifo, false, false, false),
                    (AStarTieBreak::Fifo, true, false, false),
                    (AStarTieBreak::Modification, false, false, false),
                    (AStarTieBreak::Modification, true, false, false),
                    (AStarTieBreak::Fifo, false, true, true),
                    (AStarTieBreak::Fifo, true, true, true),
                    (AStarTieBreak::Modification, false, true, true),
                    (AStarTieBreak::Modification, true, true, true),
                ] {
                    let result = search(
                        p,
                        &Config {
                            strategy: SearchStrategy::Makespan,
                            flaws,
                            astar_tie: tie,
                            defer_makespan_frontier: deferred,
                            causal_makespan_bound: causal,
                            prune_missing_support: prune,
                            node_limit: Some(100000),
                            ..Config::default()
                        },
                    )
                    .unwrap();
                    let actual = match result.outcome {
                        Outcome::Solved(s) => Some(s.schedule.unwrap().makespan),
                        Outcome::NoSolution => None,
                        other => panic!("case {case}: {other:?}"),
                    };
                    assert_eq!(
                        actual, expected,
                        "case {case}, tie {tie:?}, flaws {flaws:?}, causal {causal}"
                    );
                }
            }
        }
    }
}

#[test]
fn limits_empty_network_and_costs_do_not_change_durations() {
    let p = problem(vec![], 1, vec![method(0, &[], &[])], vec![], vec![]);
    assert_eq!(solve(&p).schedule.unwrap().makespan, 0);
    let mut a = action(&[], &[], &[]);
    a.cost = 0;
    let p = problem(
        vec![a],
        1,
        vec![method(1, &[0, 0], &[(0, 1)])],
        vec![],
        vec![],
    );
    let s = solve(&p);
    assert_eq!(s.cost, 0);
    assert_eq!(s.schedule.unwrap().makespan, 2);
    for (config, reason) in [
        (
            Config {
                node_limit: Some(0),
                ..Config::default()
            },
            StopReason::NodeLimit,
        ),
        (
            Config {
                max_depth: Some(0),
                ..Config::default()
            },
            StopReason::DepthLimit,
        ),
        (
            Config {
                deadline: Some(std::time::Instant::now()),
                ..Config::default()
            },
            StopReason::Deadline,
        ),
    ] {
        let r = search(
            &p,
            &Config {
                strategy: SearchStrategy::Makespan,
                ..config
            },
        )
        .unwrap();
        assert!(matches!(r.outcome,Outcome::Stopped(actual) if actual==reason));
    }
    assert!(search(
        &p,
        &Config {
            strategy: SearchStrategy::Makespan,
            support_bound: true,
            ..Config::default()
        }
    )
    .is_err());
}

#[test]
fn validator_rejects_missing_inherited_order_even_when_times_obey_it() {
    let p = problem(
        vec![action(&[], &[], &[])],
        1,
        vec![method(1, &[0, 0], &[(0, 1)])],
        vec![],
        vec![],
    );
    let s = solve(&p);
    let mut bad = s.schedule.unwrap();
    bad.orderings.clear();
    assert!(validate_schedule(&p, &s.certificate, &bad).is_err());
}

#[test]
fn focused_support_preserves_recursive_nested_concurrent_achievers() {
    // Both nested branches can supply f0; recursion must not force either
    // achiever to be ordered after the other. The optimal three actions span 2.
    let p = problem(
        vec![action(&[], &[0], &[]), action(&[0], &[], &[])],
        3,
        vec![
            method(2, &[2], &[]),
            method(2, &[0], &[]),
            method(3, &[2], &[]),
            method(4, &[3, 3, 1], &[]),
        ],
        vec![],
        vec![],
    );
    for tie in [AStarTieBreak::Fifo, AStarTieBreak::Modification] {
        for (deferred, causal) in [(false, false), (true, false), (false, true), (true, true)] {
            let result = search(
                &p,
                &Config {
                    strategy: SearchStrategy::Makespan,
                    flaws: FlawSelection::Focused,
                    unit_cycles: UnitCyclePolicy::Prune,
                    astar_tie: tie,
                    defer_makespan_frontier: deferred,
                    causal_makespan_bound: causal,
                    node_limit: Some(10000),
                    ..Config::default()
                },
            )
            .unwrap();
            let Outcome::Solved(s) = result.outcome else {
                panic!("expected solution, got {:?}", result.outcome)
            };
            assert_eq!(s.schedule.unwrap().makespan, 2);
        }
    }
}

#[test]
fn explicit_auxiliaries_have_zero_duration_and_equal_time_orders_are_checked() {
    let p = problem(
        vec![action(&[0], &[], &[]), action(&[], &[0], &[])],
        1,
        // The producer has a greater occurrence ID: timestamp/ID sorting is wrong.
        vec![method(2, &[0, 1], &[(1, 0)])],
        vec![],
        vec![],
    )
    .with_primitive_kinds(vec![PrimitiveKind::MethodGuard, PrimitiveKind::Bookkeeping])
    .unwrap();
    let s = solve(&p);
    let schedule = s.schedule.as_ref().unwrap();
    assert_eq!(schedule.makespan, 0);
    assert_eq!(
        s.certificate
            .steps
            .iter()
            .map(|s| s.task)
            .collect::<Vec<_>>(),
        [1, 0]
    );
    let mut cyclic = schedule.clone();
    let a = s.certificate.steps[0].id;
    let b = s.certificate.steps[1].id;
    cyclic.orderings.push((b, a));
    assert!(validate_schedule(&p, &s.certificate, &cyclic)
        .unwrap_err()
        .contains("cyclic"));
    let mut unsupported = schedule.clone();
    unsupported.links.clear();
    assert!(validate_schedule(&p, &s.certificate, &unsupported).is_err());
}

// Independent oracle for mixed durations: enumerate every directed graph on the
// occurrences, reject cycles, close it, check fixed protected support, then sum
// durations along paths. Unlike the unit-layer oracle this includes strict
// orderings between zero-duration events at identical timestamps.
fn weighted_oracle(p: &Problem, m: &Method) -> Option<u64> {
    let n = m.subtasks.len();
    let pairs = (0..n)
        .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
        .collect::<Vec<_>>();
    let mut best = None;
    for mut code in 0..3usize.pow(pairs.len() as u32) {
        let mut before = vec![vec![false; n]; n];
        for &(a, b) in &pairs {
            match code % 3 {
                1 => before[a][b] = true,
                2 => before[b][a] = true,
                _ => {}
            }
            code /= 3;
        }
        for k in 0..n {
            for a in 0..n {
                for b in 0..n {
                    before[a][b] |= before[a][k] && before[k][b];
                }
            }
        }
        if (0..n).any(|a| before[a][a]) || m.orderings.iter().any(|&(a, b)| !before[a][b]) {
            continue;
        }
        let valid = (0..=n).all(|c| {
            let pre = if c == n {
                p.goal()
            } else {
                &p.actions()[m.subtasks[c]].preconditions
            };
            pre.iter().all(|fact| {
                (0..=n).any(|producer| {
                    let adds = if producer == n {
                        p.initial()
                    } else {
                        &p.actions()[m.subtasks[producer]].add
                    };
                    (producer == n || c == n || (producer != c && before[producer][c]))
                        && adds.contains(fact)
                        && (0..n).all(|d| {
                            d == producer
                                || d == c
                                || !p.actions()[m.subtasks[d]].delete.contains(fact)
                                || (producer != n && before[d][producer])
                                || (c != n && before[c][d])
                        })
                })
            })
        });
        if !valid {
            continue;
        }
        let mut ends = vec![0u64; n];
        for _ in 0..n {
            let old = ends.clone();
            for b in 0..n {
                ends[b] = p.duration(m.subtasks[b])
                    + (0..n)
                        .filter(|&a| before[a][b])
                        .map(|a| old[a])
                        .max()
                        .unwrap_or(0);
            }
        }
        let span = ends.into_iter().max().unwrap_or(0);
        best = Some(best.map_or(span, |b: u64| b.min(span)));
    }
    best
}

#[test]
fn mixed_durations_match_exhaustive_partial_order_oracle() {
    let mut seed = 971u64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 32
    };
    for case in 0..80 {
        let mut actions = Vec::new();
        let mut kinds = Vec::new();
        for _ in 0..4 {
            let pre = (0..3).filter(|_| draw() % 4 == 0).collect::<Vec<_>>();
            let add = (0..3).filter(|_| draw() % 4 == 0).collect::<Vec<_>>();
            let del = (0..3)
                .filter(|f| !add.contains(f) && draw() % 4 == 0)
                .collect::<Vec<_>>();
            actions.push(action(&pre, &add, &del));
            kinds.push(if draw() % 2 == 0 {
                PrimitiveKind::Action
            } else {
                PrimitiveKind::Bookkeeping
            });
        }
        let mut methods = Vec::new();
        for _ in 0..2 {
            let subtasks = (0..4).map(|_| (draw() % 4) as usize).collect::<Vec<_>>();
            let edges = (0..3)
                .filter_map(|i| (draw() % 2 == 0).then_some((i, i + 1)))
                .collect::<Vec<_>>();
            methods.push(method(4, &subtasks, &edges));
        }
        let initial = (0..3).filter(|_| draw() % 2 == 0).collect();
        let goal = (0..3).filter(|_| draw() % 4 == 0).collect();
        let p = problem(actions, 1, methods, initial, goal)
            .with_primitive_kinds(kinds.clone())
            .unwrap();
        let expected = p
            .methods()
            .iter()
            .filter_map(|m| weighted_oracle(&p, m))
            .min();
        let mut nested_methods = (0..4).map(|a| method(4 + a, &[a], &[])).collect::<Vec<_>>();
        nested_methods.extend(p.methods().iter().map(|m| {
            method(
                8,
                &m.subtasks.iter().map(|a| a + 4).collect::<Vec<_>>(),
                &m.orderings,
            )
        }));
        let nested = problem(
            p.actions().to_vec(),
            5,
            nested_methods,
            p.initial().to_vec(),
            p.goal().to_vec(),
        )
        .with_primitive_kinds(kinds)
        .unwrap();
        for p in [&p, &nested] {
            for flaws in [FlawSelection::Interleaved, FlawSelection::Focused] {
                for (prune, causal) in [(false, false), (true, false), (true, true)] {
                    for deferred in [false, true] {
                        let r = search(
                            p,
                            &Config {
                                strategy: SearchStrategy::Makespan,
                                flaws,
                                astar_tie: AStarTieBreak::Modification,
                                prune_missing_support: prune,
                                causal_makespan_bound: causal,
                                defer_makespan_frontier: deferred,
                                node_limit: Some(100000),
                                ..Config::default()
                            },
                        )
                        .unwrap();
                        let actual = match r.outcome {
                            Outcome::Solved(s) => Some(s.schedule.unwrap().makespan),
                            Outcome::NoSolution => None,
                            other => panic!("{other:?}"),
                        };
                        assert_eq!(
                            actual, expected,
                            "case {case}, prune {prune}, causal {causal}, flaws {flaws:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn resource_stops_are_not_unsolvability_and_frontier_never_exceeds_budget() {
    let p = problem(
        vec![action(&[], &[], &[])],
        1,
        vec![
            method(1, &[0], &[]),
            method(1, &[0, 0], &[]),
            method(1, &[0, 0, 0], &[]),
        ],
        vec![],
        vec![],
    );
    for strategy in [
        SearchStrategy::BreadthFirst,
        SearchStrategy::AStar,
        SearchStrategy::Greedy,
        SearchStrategy::Makespan,
    ] {
        for deferred in [false, true] {
            for limit in [0, 1, 2] {
                let r = search(
                    &p,
                    &Config {
                        strategy,
                        frontier_limit: Some(limit),
                        defer_makespan_frontier: deferred,
                        ..Config::default()
                    },
                )
                .unwrap();
                assert!(matches!(
                    r.outcome,
                    Outcome::Stopped(StopReason::FrontierLimit)
                ));
                assert!(r.stats.max_queued <= limit);
            }
            #[cfg(target_os = "linux")]
            {
                let r = search(
                    &p,
                    &Config {
                        strategy,
                        memory_limit_mib: Some(0),
                        ..Config::default()
                    },
                )
                .unwrap();
                assert!(matches!(
                    r.outcome,
                    Outcome::Stopped(StopReason::MemoryLimit)
                ));
                assert!(r.stats.peak_rss_kib > 0);
            }
        }
    }
}
