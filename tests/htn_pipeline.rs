#![cfg(feature = "htn")]

use potoroo::htn::{pipeline, search, Config, Outcome};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

fn external_tools() -> Option<pipeline::Tools> {
    match (
        std::env::var_os("POTOROO_HTN_PARSER"),
        std::env::var_os("POTOROO_HTN_GROUNDER"),
    ) {
        (Some(parser), Some(grounder)) => Some(pipeline::Tools {
            parser: parser.into(),
            grounder: grounder.into(),
        }),
        _ => {
            assert!(std::env::var_os("POTOROO_HTN_REQUIRE_EXTERNAL").is_none(),
                "POTOROO_HTN_REQUIRE_EXTERNAL requires both POTOROO_HTN_PARSER and POTOROO_HTN_GROUNDER; integration cannot be skipped");
            eprintln!("skipping external HTN integration: set POTOROO_HTN_PARSER and POTOROO_HTN_GROUNDER");
            None
        }
    }
}

#[test]
fn grounded_cli_requires_no_external_tools() {
    let path = std::env::temp_dir().join(format!("potoroo-htn-cli-{}.sas", std::process::id()));
    // Zero facts/actions; root has a genuinely empty decomposition.
    fs::write(
        &path,
        "0\n0\n0\n0\n0\n0\n-1\n-1\n1\n1 root[]\n0\n1\nempty\n0\n-1\n-1\n",
    )
    .unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_potoroo-htn"))
            .args(args)
            .arg(&path)
            .env("POTOROO_HTN_GROUNDER", "/missing/grounder")
            .env("POTOROO_HTN_PARSER", "/missing/parser")
            .output()
            .unwrap()
    };
    let solved = run(&["--grounded"]);
    assert!(
        solved.status.success(),
        "{}",
        String::from_utf8_lossy(&solved.stderr)
    );
    assert!(String::from_utf8_lossy(&solved.stdout).contains("==>\nroot 1\n1 root[] -> empty\n<=="));
    for strategy in ["bfs", "astar", "gbfs", "makespan"] {
        for flaws in [
            "decomposition-first",
            "interleaved",
            "focused",
            "systematic",
        ] {
            let output = run(&["--grounded", "--search", strategy, "--flaws", flaws]);
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            if strategy == "makespan" {
                assert!(String::from_utf8_lossy(&output.stderr)
                    .contains("makespan=0 makespan_optimal=true duration=unit semantics=pocl"));
            }
            let expected = format!("cost_optimal={}", strategy == "astar");
            assert!(String::from_utf8_lossy(&output.stderr).contains(&expected));
            let bounded = run(&[
                "--grounded",
                "--search",
                strategy,
                "--flaws",
                flaws,
                "--max-depth",
                "0",
            ]);
            assert_eq!(bounded.status.code(), Some(2));
        }
    }
    let compact = run(&[
        "--grounded",
        "--search",
        "makespan",
        "--flaws",
        "focused",
        "--astar-tie",
        "modification",
        "--defer-makespan-frontier",
        "--causal-makespan-bound",
    ]);
    assert!(
        compact.status.success(),
        "{}",
        String::from_utf8_lossy(&compact.stderr)
    );
    assert!(String::from_utf8_lossy(&compact.stderr).contains("makespan=0 makespan_optimal=true"));
    let invalid = run(&["--grounded", "--search", "astar", "--causal-makespan-bound"]);
    assert_eq!(invalid.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("requires --search makespan"));
    for tdg in ["recompute", "lazy", "lazy-cached"] {
        for tie in ["fifo", "larger-g", "modification"] {
            let recomputed = run(&[
                "--grounded",
                "--search",
                "astar",
                "--tdg",
                tdg,
                "--astar-tie",
                tie,
            ]);
            assert!(recomputed.status.success());
            assert_eq!(recomputed.stdout, solved.stdout);
            // Root has only one method: only the initial TDG needs recomputation.
            assert!(String::from_utf8_lossy(&recomputed.stderr).contains("tdg_recomputed=1"));
            assert!(String::from_utf8_lossy(&recomputed.stderr).contains("max_f_plateau=2"));
        }
    }
    assert!(!run(&["--grounded", "--astar-tie", "unknown"])
        .status
        .success());
    for cycles in ["keep", "prune"] {
        let output = run(&["--grounded", "--unit-cycles", cycles]);
        assert!(output.status.success());
        assert_eq!(output.stdout, solved.stdout);
        assert!(String::from_utf8_lossy(&output.stderr).contains("unit_cycles_pruned=0"));
    }
    assert!(!run(&["--grounded", "--unit-cycles", "unknown"])
        .status
        .success());
    let support = run(&["--grounded", "--support-bound"]);
    assert!(support.status.success());
    assert_eq!(support.stdout, solved.stdout);
    assert!(String::from_utf8_lossy(&support.stderr).contains("support_evaluated=2"));
    let relaxed = run(&["--grounded", "--support-bound", "--relaxed-bound"]);
    assert!(relaxed.status.success());
    assert_eq!(relaxed.stdout, solved.stdout);
    assert!(String::from_utf8_lossy(&relaxed.stderr).contains("relaxed_evaluated=2"));
    assert!(!run(&["--grounded", "--search", "unknown"]).status.success());
    let limited = run(&["--grounded", "--limit", "0"]);
    assert_eq!(limited.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&limited.stdout).contains("node limit"));
    let timed = run(&["--grounded", "--time-limit", "0"]);
    assert_eq!(timed.status.code(), Some(2));
    let bad = run(&["--grounded", "--time-limit", "NaN"]);
    assert!(!bad.status.success());
    fs::remove_file(path).unwrap();
}

#[test]
fn panda_pipeline_certificate_verifies_against_original_hddl() {
    for flaws in [
        potoroo::htn::FlawSelection::Interleaved,
        potoroo::htn::FlawSelection::Systematic,
    ] {
        for tdg in [
            potoroo::htn::TdgMode::Static,
            potoroo::htn::TdgMode::Recompute,
            potoroo::htn::TdgMode::Lazy,
            potoroo::htn::TdgMode::LazyCached,
        ] {
            for astar_tie in [
                potoroo::htn::AStarTieBreak::Fifo,
                potoroo::htn::AStarTieBreak::LargerG,
                potoroo::htn::AStarTieBreak::Modification,
            ] {
                for support_bound in [false, true] {
                    for relaxed_bound in [false, true] {
                        verify_panda_certificate(
                            flaws,
                            tdg,
                            astar_tie,
                            support_bound,
                            relaxed_bound,
                        );
                    }
                }
            }
        }
    }
}

fn verify_panda_certificate(
    flaws: potoroo::htn::FlawSelection,
    tdg: potoroo::htn::TdgMode,
    astar_tie: potoroo::htn::AStarTieBreak,
    support_bound: bool,
    relaxed_bound: bool,
) {
    let Some(tools) = external_tools() else {
        return;
    };
    let domain = PathBuf::from("examples/htn/interleave-domain.hddl");
    let problem = PathBuf::from("examples/htn/interleave-problem.hddl");
    let deadline = Some(Instant::now() + Duration::from_secs(30));
    let model = pipeline::load(
        pipeline::Input::Hddl {
            domain: &domain,
            problem: &problem,
        },
        &tools,
        deadline,
    )
    .unwrap();
    let result = search(
        &model,
        &Config {
            node_limit: Some(10_000),
            deadline,
            strategy: potoroo::htn::SearchStrategy::AStar,
            flaws,
            tdg,
            astar_tie,
            support_bound,
            relaxed_bound,
            ..Config::default()
        },
    )
    .unwrap();
    let Outcome::Solved(solution) = result.outcome else {
        panic!("expected solution")
    };
    let names: Vec<_> = solution
        .certificate
        .steps
        .iter()
        .map(|s| model.tasks()[s.task].name.as_str())
        .collect();
    assert_eq!(names, ["prepare[]", "consume[]", "finish[]"]);
    let root = std::env::temp_dir().join(format!("potoroo-htn-verify-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    verify_with_panda(
        &tools,
        &domain,
        &problem,
        &solution.certificate.to_panda(&model).unwrap(),
        &root,
    );
    fs::remove_dir_all(root).unwrap();
}

fn verify_with_panda(
    tools: &pipeline::Tools,
    domain: &Path,
    problem: &Path,
    certificate: &str,
    root: &Path,
) {
    let raw = root.join("raw.plan");
    let converted = root.join("converted.plan");
    fs::write(&raw, certificate).unwrap();
    let conversion = Command::new(&tools.parser)
        .arg("--panda-converter")
        .arg(&raw)
        .arg(&converted)
        .output()
        .unwrap();
    assert!(
        conversion.status.success(),
        "{}",
        String::from_utf8_lossy(&conversion.stderr)
    );
    let checked = Command::new(&tools.parser)
        .args(["--verify=0", "--no-colour"])
        .arg(domain)
        .arg(problem)
        .arg(converted)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&checked.stdout);
    assert!(
        checked.status.success() && stdout.contains("Plan verification result: true"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&checked.stderr)
    );
}

#[test]
fn panda_verifies_original_methods_after_unit_cycle_pruning() {
    use potoroo::htn::{AStarTieBreak, SearchStrategy, TdgMode, UnitCyclePolicy};
    let Some(tools) = external_tools() else {
        return;
    };
    let root = std::env::temp_dir().join(format!("potoroo-htn-cycles-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let domain = root.join("domain.hddl");
    let problem = root.join("problem.hddl");
    fs::write(
        &domain,
        r#"(define (domain unit-cycles)
      (:requirements :typing :hierarchy)
      (:predicates (done))
      (:task r :parameters ())
      (:task a :parameters ())
      (:task b :parameters ())
      (:task c :parameters ())
      (:method enter :parameters () :task (r) :subtasks (a))
      (:method empty-exit :parameters () :task (r) :subtasks ())
      (:method return :parameters () :task (a) :subtasks (r))
      (:method finite-exit :parameters () :task (a) :subtasks (b))
      (:method middle :parameters () :task (b) :subtasks (c))
      (:method leaf :parameters () :task (c) :subtasks (finish))
      (:action finish :parameters () :precondition () :effect (done)))"#,
    )
    .unwrap();
    fs::write(
        &problem,
        r#"(define (problem cycle-example)
      (:domain unit-cycles)
      (:htn :parameters () :subtasks (r))
      (:init)
      (:goal (done)))"#,
    )
    .unwrap();
    let model = pipeline::load(
        pipeline::Input::Hddl {
            domain: &domain,
            problem: &problem,
        },
        &tools,
        Some(Instant::now() + Duration::from_secs(30)),
    )
    .unwrap();
    for tdg in [
        TdgMode::Static,
        TdgMode::Recompute,
        TdgMode::Lazy,
        TdgMode::LazyCached,
    ] {
        for astar_tie in [
            AStarTieBreak::Fifo,
            AStarTieBreak::LargerG,
            AStarTieBreak::Modification,
        ] {
            let result = search(
                &model,
                &Config {
                    strategy: SearchStrategy::AStar,
                    unit_cycles: UnitCyclePolicy::Prune,
                    tdg,
                    astar_tie,
                    node_limit: Some(100),
                    ..Config::default()
                },
            )
            .unwrap();
            assert!(result.stats.unit_cycles_pruned > 0);
            let Outcome::Solved(solution) = result.outcome else {
                panic!("expected solution")
            };
            assert!(solution.cost_optimal);
            verify_with_panda(
                &tools,
                &domain,
                &problem,
                &solution.certificate.to_panda(&model).unwrap(),
                &root,
            );
        }
    }
    fs::remove_dir_all(root).unwrap();
}

#[cfg(unix)]
#[test]
fn external_failures_and_deadlines_are_distinct_from_search_exhaustion() {
    use std::os::unix::fs::PermissionsExt;
    let root = std::env::temp_dir().join(format!("potoroo htn tools {}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let grounder = root.join("fake grounder");
    fs::write(
        &grounder,
        "#!/bin/sh\nprintf 'sentinel grounding failure\\n' >&2\nexit 9\n",
    )
    .unwrap();
    fs::set_permissions(&grounder, fs::Permissions::from_mode(0o700)).unwrap();
    let tools = pipeline::Tools {
        parser: root.join("absent"),
        grounder: grounder.clone(),
    };
    let lifted = root.join("input.htn");
    let failure = pipeline::load(pipeline::Input::Lifted(&lifted), &tools, None).unwrap_err();
    assert!(
        matches!(failure, pipeline::Error::Failed(ref text) if text.contains("sentinel grounding failure"))
    );
    fs::write(&grounder, "#!/bin/sh\nexec sleep 5\n").unwrap();
    let start = Instant::now();
    let timed = pipeline::load(
        pipeline::Input::Lifted(&lifted),
        &tools,
        Some(start + Duration::from_millis(50)),
    )
    .unwrap_err();
    assert!(matches!(timed, pipeline::Error::Deadline), "{timed:?}");
    assert!(start.elapsed() < Duration::from_secs(3));
    fs::remove_file(&grounder).unwrap();
    let missing = pipeline::load(pipeline::Input::Lifted(&lifted), &tools, None).unwrap_err();
    assert!(
        matches!(missing, pipeline::Error::Failed(ref text) if text.contains("could not run PANDA grounder"))
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn panda_makespan_and_frontend_provenance_verify_against_hddl() {
    use potoroo::htn::{
        input::DurationMode, makespan::validate_schedule, PrimitiveKind, SearchStrategy,
    };
    let Some(tools) = external_tools() else {
        return;
    };
    let root = std::env::temp_dir().join(format!("potoroo-htn-durations-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let domain = PathBuf::from("examples/htn/guards-domain.hddl");
    let problem = PathBuf::from("examples/htn/guards-problem.hddl");
    for durations in [DurationMode::Unit, DurationMode::Frontend] {
        let model = pipeline::load_with_durations(
            pipeline::Input::Hddl {
                domain: &domain,
                problem: &problem,
            },
            &tools,
            Some(Instant::now() + Duration::from_secs(30)),
            durations,
        )
        .unwrap();
        if durations == DurationMode::Frontend {
            assert!((0..model.actions().len())
                .any(|t| model.primitive_kind(t) == Some(PrimitiveKind::MethodGuard)));
            // A zero-cost source action stays a real action with duration one.
            assert!(model.actions().iter().enumerate().any(|(t, a)| a.cost == 0
                && model.primitive_kind(t) == Some(PrimitiveKind::Action)
                && model.duration(t) == 1));
        }
        for (prune, causal) in [(false, false), (true, false), (true, true)] {
            let result = search(
                &model,
                &Config {
                    strategy: SearchStrategy::Makespan,
                    flaws: potoroo::htn::FlawSelection::Focused,
                    prune_missing_support: prune,
                    causal_makespan_bound: causal,
                    defer_makespan_frontier: true,
                    node_limit: Some(10000),
                    ..Config::default()
                },
            )
            .unwrap();
            let Outcome::Solved(s) = result.outcome else {
                panic!("expected makespan solution");
            };
            let expected = if durations == DurationMode::Unit {
                3
            } else {
                2
            };
            assert_eq!(s.schedule.as_ref().unwrap().makespan, expected);
            assert_eq!(
                validate_schedule(&model, &s.certificate, s.schedule.as_ref().unwrap()).unwrap(),
                expected
            );
            verify_with_panda(
                &tools,
                &domain,
                &problem,
                &s.certificate.to_panda(&model).unwrap(),
                &root,
            );
        }
    }
    let cli = Command::new(env!("CARGO_BIN_EXE_potoroo-htn"))
        .args([
            "--search",
            "makespan",
            "--durations",
            "frontend",
            "--prune-missing-support",
        ])
        .arg("--parser")
        .arg(&tools.parser)
        .arg("--grounder")
        .arg(&tools.grounder)
        .arg(&domain)
        .arg(&problem)
        .output()
        .unwrap();
    assert!(
        cli.status.success(),
        "{}",
        String::from_utf8_lossy(&cli.stderr)
    );
    assert!(String::from_utf8_lossy(&cli.stderr)
        .contains("makespan=2 makespan_optimal=true duration=frontend"));
    verify_with_panda(
        &tools,
        &domain,
        &problem,
        &String::from_utf8_lossy(&cli.stdout),
        &root,
    );
    // PANDA inserts a primitive no-op for an empty method. Its explicit
    // bookkeeping origin must survive grounding and yield a zero-span plan.
    let empty_domain = root.join("empty-domain.hddl");
    let empty_problem = root.join("empty-problem.hddl");
    fs::write(&empty_domain, "(define (domain empty) (:requirements :typing :hierarchy) (:predicates (unused)) (:task root :parameters ()) (:method nothing :parameters () :task (root) :subtasks ()))").unwrap();
    fs::write(&empty_problem, "(define (problem empty-example) (:domain empty) (:htn :parameters () :subtasks (root)) (:init))").unwrap();
    let model = pipeline::load_with_durations(
        pipeline::Input::Hddl {
            domain: &empty_domain,
            problem: &empty_problem,
        },
        &tools,
        Some(Instant::now() + Duration::from_secs(30)),
        DurationMode::Frontend,
    )
    .unwrap();
    assert!((0..model.actions().len())
        .any(|t| model.primitive_kind(t) == Some(PrimitiveKind::Bookkeeping)));
    let result = search(
        &model,
        &Config {
            strategy: SearchStrategy::Makespan,
            ..Config::default()
        },
    )
    .unwrap();
    let Outcome::Solved(s) = result.outcome else {
        panic!("expected empty method solution");
    };
    assert_eq!(s.schedule.as_ref().unwrap().makespan, 0);
    verify_with_panda(
        &tools,
        &empty_domain,
        &empty_problem,
        &s.certificate.to_panda(&model).unwrap(),
        &root,
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn duration_metadata_is_complete_explicit_and_strict() {
    use potoroo::htn::input::{read_with_durations, DurationMode};
    let base = "0\n0\n0\n0\n0\n2\n0\n-1\n-1\n-1\n1\n-1\n-1\n-1\n-1\n-1\n3\n0 __method_precondition_user[]\n0 ordinary-name[]\n1 root[]\n2\n1\nm\n2\n0 1 -1\n0 1 -1\n";
    let metadata = "; potoroo-durations-v1 2\n; potoroo-duration 0 action\n; potoroo-duration 1 method-guard\n";
    let source = format!("{base}{metadata}");
    let p = read_with_durations(&source, DurationMode::Frontend).unwrap();
    assert_eq!((p.duration(0), p.duration(1)), (1, 0));
    let p = read_with_durations(&source, DurationMode::Unit).unwrap();
    assert_eq!((p.duration(0), p.duration(1)), (1, 1));
    for tail in ["", "; potoroo-durations-v2 2\n", "; potoroo-durations-v1 2\n; potoroo-duration 0 action\n",
        "; potoroo-durations-v1 2\n; potoroo-duration 0 action\n; potoroo-duration 0 method-guard\n",
        "; potoroo-durations-v1 2\n; potoroo-duration 0 action\n; potoroo-duration 2 method-guard\n",
        "; potoroo-durations-v1 2\n; potoroo-duration 0 action\n; potoroo-duration 1 unsupported\n"] {
        assert!(read_with_durations(&format!("{base}{tail}"), DurationMode::Frontend).is_err(), "{tail}");
    }
}
