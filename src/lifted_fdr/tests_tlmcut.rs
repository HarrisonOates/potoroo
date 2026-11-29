//! Tests for the admissible lifted FDR heuristics (`relaxed`, `tlmcut`,
//! `oclp`).
use super::plan::{refine_open, Ctx, GlobalTypes, Plan};
use super::relaxed::{BuildError, GroundFact, Relaxed, GROUND_LIMIT, SCALE};
use super::task::{LValue, LiftedTask};
use super::tests::load;
use crate::bindings::TypeContext;
use crate::domain::Domain;
use crate::problem::Problem;

pub(crate) const GRIPPER_DOMAIN: &str = "(define (domain gripper-strips)
 (:predicates (room ?r) (ball ?b) (gripper ?g) (at-robby ?r) (at ?b ?r) (free ?g) (carry ?o ?g))
 (:action move :parameters (?from ?to)
   :precondition (and (room ?from) (room ?to) (at-robby ?from))
   :effect (and (at-robby ?to) (not (at-robby ?from))))
 (:action pick :parameters (?obj ?room ?gripper)
   :precondition (and (ball ?obj) (room ?room) (gripper ?gripper) (at ?obj ?room) (at-robby ?room) (free ?gripper))
   :effect (and (carry ?obj ?gripper) (not (at ?obj ?room)) (not (free ?gripper))))
 (:action drop :parameters (?obj ?room ?gripper)
   :precondition (and (ball ?obj) (room ?room) (gripper ?gripper) (carry ?obj ?gripper) (at-robby ?room))
   :effect (and (at ?obj ?room) (free ?gripper) (not (carry ?obj ?gripper)))))";

pub(crate) const GRIPPER_PROBLEM: &str = "(define (problem g2) (:domain gripper-strips)
 (:objects rooma roomb ball1 ball2 left right)
 (:init (room rooma) (room roomb) (ball ball1) (ball ball2) (gripper left) (gripper right)
   (at-robby rooma) (free left) (free right) (at ball1 rooma) (at ball2 rooma))
 (:goal (and (at ball1 roomb) (at ball2 roomb))))";

/// Runs `f` with a compiled task's refinement context.
pub(crate) fn with_ctx<R>(domain: &Domain, problem: &Problem, f: impl FnOnce(&Ctx) -> R) -> R {
    let task = LiftedTask::compile(domain, problem).expect("compile");
    let global = GlobalTypes(task.var_types.clone());
    let types = TypeContext {
        types: &domain.types,
        objects: &problem.objects,
        constants: &domain.constants,
        step_vars: &global,
    };
    let ctx = Ctx::new(&task, types);
    f(&ctx)
}

fn count_schema(ctx: &Ctx, relaxed: &Relaxed, name: &str) -> usize {
    relaxed
        .schema_of
        .iter()
        .filter(|&&s| ctx.task.schemas[s as usize].name == name)
        .count()
}

#[test]
fn gripper_grounds_expected_actions() {
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        // `move` has no inequality: all four room pairs.
        assert_eq!(count_schema(ctx, &relaxed, "move"), 4);
        assert_eq!(count_schema(ctx, &relaxed, "pick"), 8);
        assert_eq!(count_schema(ctx, &relaxed, "drop"), 8);
        assert!(relaxed.costs.iter().all(|&c| c == SCALE));
        assert_eq!(relaxed.costs.len(), relaxed.task.num_actions());
    });
}

#[test]
fn relaxed_facts_cover_random_walks() {
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    let states = super::tests::random_walk_states(&domain, &problem, 200, 12);
    assert!(states.len() > 20);
    with_ctx(&domain, &problem, |ctx| {
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        for state in &states {
            for ((var, inv), value) in state {
                let LValue::Part { part, args } = value else {
                    continue;
                };
                let fact = GroundFact {
                    var: *var,
                    inv: inv.clone(),
                    value: Some((*part, args.iter().map(|t| t.as_object()).collect())),
                };
                assert!(relaxed.fact_id(&fact).is_some(), "unreached {fact:?}");
            }
        }
    });
}

/// The root's child that supports the first goal with a new step.
pub(crate) fn first_new_step(ctx: &Ctx) -> Plan {
    let root = Plan::initial(ctx).unwrap();
    let open = *root.opens.iter().next().unwrap();
    refine_open(ctx, &root, open, None)
        .into_iter()
        .map(|(_, plan)| plan)
        .find(|plan| plan.num_steps() == 1)
        .expect("a new-step child")
}

#[test]
fn admitted_respects_domains() {
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        let root = Plan::initial(ctx).unwrap();
        // A ground goal admits exactly its own fact.
        let goal = *root.opens.iter().next().unwrap();
        let fact = ctx.condition(&root, goal.consumer(), goal.cond);
        assert_eq!(
            relaxed
                .admitted(ctx, &root, goal.consumer(), fact, 512)
                .unwrap()
                .len(),
            1
        );
        // `drop(ball1, roomb, ?g)` needs `carry(ball1, ?g)`: one fact per gripper.
        let child = first_new_step(ctx);
        let sizes: Vec<usize> = child
            .opens
            .iter()
            .filter(|open| open.consumer() == 1)
            .map(|open| {
                let fact = ctx.condition(&child, 1, open.cond);
                relaxed.admitted(ctx, &child, 1, fact, 512).unwrap().len()
            })
            .collect();
        assert!(sizes.contains(&2), "{sizes:?}");
        assert!(sizes.iter().all(|&n| n == 1 || n == 2), "{sizes:?}");
    });
}

#[test]
fn admitted_over_limit_is_none() {
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        let child = first_new_step(ctx);
        let over = child
            .opens
            .iter()
            .filter(|open| open.consumer() == 1)
            .filter(|open| {
                relaxed
                    .admitted(ctx, &child, 1, ctx.condition(&child, 1, open.cond), 1)
                    .is_none()
            })
            .count();
        assert_eq!(over, 1);
    });
}

#[test]
fn grounding_limit_errors() {
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        assert!(matches!(
            Relaxed::build(ctx, 3),
            Err(BuildError::TooLarge { limit: 3, .. })
        ));
    });
}

const SWAP_DOMAIN: &str = "(define (domain swap)
 (:predicates (on ?x) (off ?x))
 (:action flip :parameters (?x ?y)
   :precondition (and (on ?x) (off ?y) (not (= ?x ?y)))
   :effect (and (off ?x) (not (on ?x)) (on ?y) (not (off ?y)))))";

const SWAP_PROBLEM: &str = "(define (problem s) (:domain swap)
 (:objects a b c)
 (:init (on a) (off b) (off c))
 (:goal (and (on c))))";

#[test]
fn unequal_parameters_are_respected() {
    let (domain, problem) = load(SWAP_DOMAIN, SWAP_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        // Ordered pairs of distinct objects among three.
        assert_eq!(relaxed.schema_of.len(), 6);
    });
}

// ---- Task 3: cut component, LMCUT, BLIND ----

use super::heuristic::{Estimator, Kind};
use super::tlmcut::Cuts;

pub(crate) const ONE_BALL: &str = "(define (problem g1) (:domain gripper-strips)
 (:objects rooma roomb ball1 left right)
 (:init (room rooma) (room roomb) (ball ball1) (gripper left) (gripper right)
   (at-robby rooma) (free left) (free right) (at ball1 rooma))
 (:goal (and (at ball1 roomb))))";

/// One gripper, three balls: the robot must shuttle (optimum 11, root
/// LM-cut 7).
const SHUTTLE: &str = "(define (problem g3) (:domain gripper-strips)
 (:objects rooma roomb ball1 ball2 ball3 left)
 (:init (room rooma) (room roomb) (ball ball1) (ball ball2) (ball ball3) (gripper left)
   (at-robby rooma) (free left) (at ball1 rooma) (at ball2 rooma) (at ball3 rooma))
 (:goal (and (at ball1 roomb) (at ball2 roomb) (at ball3 roomb))))";

const SOLVED_ALREADY: &str = "(define (problem g0) (:domain gripper-strips)
 (:objects rooma roomb ball1 left right)
 (:init (room rooma) (room roomb) (ball ball1) (gripper left) (gripper right)
   (at-robby rooma) (free left) (free right) (at ball1 rooma))
 (:goal (and (at ball1 rooma))))";

/// `roomc` is not a room, so nothing can be moved there.
pub(crate) const UNREACHABLE: &str = "(define (problem gx) (:domain gripper-strips)
 (:objects rooma roomb roomc ball1 left right)
 (:init (room rooma) (room roomb) (ball ball1) (gripper left) (gripper right)
   (at-robby rooma) (free left) (free right) (at ball1 rooma))
 (:goal (and (at ball1 roomc))))";

pub(crate) fn estimator(ctx: &Ctx, domain: &Domain, problem: &Problem, kind: Kind) -> Estimator {
    let mut graph = None;
    let mut estimator = Estimator::new_shared(domain, problem, kind, &mut graph);
    let mut cuts = None;
    let mut lcut = None;
    estimator
        .prepare(ctx, &mut cuts, &mut lcut)
        .expect("grounds");
    estimator
}

pub(crate) fn solve_lane(domain: &Domain, problem: &Problem, lane: &str) -> super::Solution {
    let config = super::Config {
        lanes: vec![super::Lane::parse(lane).unwrap()],
        node_limit: 500_000,
        ..super::Config::default()
    };
    match super::solve(domain, problem, &config).expect("supported").0 {
        super::Outcome::Solved(solution) => {
            super::search::validate(domain, problem, &solution).unwrap();
            solution
        }
        _ => panic!("{lane} did not solve"),
    }
}

#[test]
fn lmcut_root_gripper() {
    // fast-downward.py d.pddl p.pddl --search 'astar(lmcut())' reports
    // "Initial heuristic value for lmcut: 5" on this task.
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let root = Plan::initial(ctx).unwrap();
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::LmCut).estimate(ctx, &root),
            5.0
        );
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::Blind).estimate(ctx, &root),
            0.0
        );
    });
}

#[test]
fn lmcut_zero_without_opens() {
    let (domain, problem) = load(GRIPPER_DOMAIN, SOLVED_ALREADY);
    with_ctx(&domain, &problem, |ctx| {
        let root = Plan::initial(ctx).unwrap();
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::LmCut).estimate(ctx, &root),
            0.0
        );
    });
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@LMCUT").cost, 0);
}

#[test]
fn lmcut_dead_when_open_unreachable() {
    let (domain, problem) = load(GRIPPER_DOMAIN, UNREACHABLE);
    with_ctx(&domain, &problem, |ctx| {
        let root = Plan::initial(ctx).unwrap();
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::LmCut).estimate(ctx, &root),
            f32::INFINITY
        );
    });
}

#[test]
fn committed_effects_are_free() {
    let (domain, problem) = load(GRIPPER_DOMAIN, ONE_BALL);
    with_ctx(&domain, &problem, |ctx| {
        let h = estimator(ctx, &domain, &problem, Kind::LmCut);
        let root = Plan::initial(ctx).unwrap();
        // pick, move, drop.
        assert_eq!(h.estimate(ctx, &root), 3.0);
        // With `drop` committed, only pick and move remain.
        assert_eq!(h.estimate(ctx, &first_new_step(ctx)), 2.0);
    });
}

#[test]
fn blind_and_lmcut_solve_gripper_optimally() {
    let (domain, problem) = load(GRIPPER_DOMAIN, ONE_BALL);
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@BLIND").cost, 3);
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@LMCUT").cost, 3);
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@LMCUT").cost, 5);
}

#[test]
fn admissible_kinds() {
    assert!(Kind::Blind.admissible() && Kind::LmCut.admissible());
    assert!(!Kind::Add.admissible() && !Kind::Tadd.admissible() && !Kind::Oc.admissible());
    for kind in [Kind::LLmCut, Kind::Tllmcut, Kind::LHmax] {
        assert!(
            kind.admissible() && kind.lifted() && !kind.needs_cuts(),
            "{kind:?}"
        );
    }
    for kind in [Kind::Blind, Kind::LmCut, Kind::Tlmcut, Kind::Add, Kind::Oc] {
        assert!(!kind.lifted(), "{kind:?}");
    }
    assert_eq!(Kind::parse("llmcut"), Ok(Kind::LLmCut));
    assert_eq!(Kind::parse("TLLMCUT"), Ok(Kind::Tllmcut));
    assert_eq!(Kind::parse("lhmax"), Ok(Kind::LHmax));
}

// ---- Task 4: token landmarks, TLMCUT ----

use super::plan::refine_threat;
use super::tlmcut::token_partition;
use super::token::{Deficiency, Tokens};

/// A token `t` is used up by each job and remade by `make`.
pub(crate) const TOKENS_DOMAIN: &str = "(define (domain tokens)
 (:predicates (token ?x) (job ?y) (have ?x) (done ?y))
 (:action use :parameters (?x ?y)
   :precondition (and (token ?x) (job ?y) (have ?x))
   :effect (and (not (have ?x)) (done ?y)))
 (:action make :parameters (?x)
   :precondition (and (token ?x))
   :effect (and (have ?x)))
 (:action double :parameters (?x ?y)
   :precondition (and (token ?x) (token ?y) (not (= ?x ?y)))
   :effect (and (have ?x) (have ?y))))";

pub(crate) const TOKENS_PROBLEM: &str = "(define (problem t2) (:domain tokens)
 (:objects t u a b)
 (:init (token t) (token u) (job a) (job b) (have t))
 (:goal (and (done a) (done b))))";

/// `both` ends `p(x)` and `p(y)`; `mk` makes `p`; `ghost` can never apply.
const BOTH_DOMAIN: &str = "(define (domain both)
 (:predicates (thing ?x) (never ?x) (p ?x) (q) (r ?x))
 (:action mk :parameters (?x)
   :precondition (thing ?x)
   :effect (p ?x))
 (:action ghost :parameters (?x)
   :precondition (and (thing ?x) (never ?x))
   :effect (r ?x))
 (:action both :parameters (?x ?y)
   :precondition (and (thing ?x) (thing ?y) (p ?x) (p ?y))
   :effect (and (not (p ?x)) (not (p ?y)) (q))))";

const BOTH_DISTINCT_DOMAIN: &str = "(define (domain both)
 (:predicates (thing ?x) (never ?x) (p ?x) (q) (r ?x))
 (:action mk :parameters (?x)
   :precondition (thing ?x)
   :effect (p ?x))
 (:action ghost :parameters (?x)
   :precondition (and (thing ?x) (never ?x))
   :effect (r ?x))
 (:action both :parameters (?x ?y)
   :precondition (and (thing ?x) (thing ?y) (p ?x) (p ?y) (not (= ?x ?y)))
   :effect (and (not (p ?x)) (not (p ?y)) (q))))";

const BOTH_PROBLEM: &str = "(define (problem b1) (:domain both)
 (:objects a b)
 (:init (thing a) (thing b) (p a))
 (:goal (and (q))))";

pub(crate) const BLOCKS_DOMAIN: &str = "(define (domain blocks)
 (:predicates (on ?x ?y) (ontable ?x) (clear ?x) (handempty) (holding ?x))
 (:action pick-up :parameters (?x)
   :precondition (and (clear ?x) (ontable ?x) (handempty))
   :effect (and (not (ontable ?x)) (not (clear ?x)) (not (handempty)) (holding ?x)))
 (:action put-down :parameters (?x)
   :precondition (holding ?x)
   :effect (and (not (holding ?x)) (clear ?x) (handempty) (ontable ?x)))
 (:action stack :parameters (?x ?y)
   :precondition (and (holding ?x) (clear ?y))
   :effect (and (not (holding ?x)) (not (clear ?y)) (clear ?x) (handempty) (on ?x ?y)))
 (:action unstack :parameters (?x ?y)
   :precondition (and (on ?x ?y) (clear ?x) (handempty))
   :effect (and (holding ?x) (clear ?y) (not (clear ?x)) (not (handempty)) (not (on ?x ?y)))))";

pub(crate) const BLOCKS_PROBLEM: &str = "(define (problem sussman) (:domain blocks)
 (:objects a b c)
 (:init (on c a) (ontable a) (ontable b) (clear c) (clear b) (handempty))
 (:goal (and (on a b) (on b c))))";

/// The first `n` plans of a breadth-first refinement (threats first, then
/// the first open condition): plans on and off any optimal path.
pub(crate) fn sample_plans(ctx: &Ctx, n: usize) -> Vec<Plan> {
    let mut queue: std::collections::VecDeque<Plan> = Plan::initial(ctx).into_iter().collect();
    let mut out = Vec::new();
    while let Some(plan) = queue.pop_front() {
        if out.len() >= n {
            break;
        }
        let children = if let Some(threat) = crate::chain::iter(&plan.threats).next() {
            refine_threat(ctx, &plan, *threat, None)
        } else if let Some(open) = plan.opens.iter().next() {
            refine_open(ctx, &plan, *open, None)
        } else {
            Vec::new()
        };
        queue.extend(children.into_iter().map(|(_, child)| child));
        out.push(plan);
    }
    out
}

fn schema_names(ctx: &Ctx, plan: &Plan) -> Vec<String> {
    (1..=plan.num_steps())
        .map(|s| ctx.schema_of(plan, s).name.clone())
        .collect()
}

pub(crate) fn panel() -> Vec<(Domain, Problem)> {
    vec![
        load(GRIPPER_DOMAIN, GRIPPER_PROBLEM),
        load(BLOCKS_DOMAIN, BLOCKS_PROBLEM),
        load(TOKENS_DOMAIN, TOKENS_PROBLEM),
        load(BOTH_DOMAIN, BOTH_PROBLEM),
    ]
}

#[test]
fn tadd_unchanged() {
    let mut compared = 0;
    for (domain, problem) in panel() {
        with_ctx(&domain, &problem, |ctx| {
            let tokens = Tokens::new(ctx.task);
            for plan in sample_plans(ctx, 2000) {
                let opens: Vec<(usize, u16)> =
                    plan.opens.iter().map(|o| (o.consumer(), o.cond)).collect();
                for charged in [&[][..], &opens[..]] {
                    let new = tokens.deficit(ctx, &plan, charged);
                    let old = tokens.deficit_reference(ctx, &plan, charged);
                    assert_eq!(new.to_bits(), old.to_bits());
                    compared += 1;
                }
            }
        });
    }
    assert!(compared > 1000);
}

/// The first sampled plan whose steps are exactly `names`.
fn plan_with(ctx: &Ctx, names: &[&str]) -> Plan {
    sample_plans(ctx, 5000)
        .into_iter()
        .find(|plan| schema_names(ctx, plan) == names)
        .unwrap_or_else(|| panic!("no sampled plan with steps {names:?}"))
}

#[test]
fn codesignating_demands_count_once() {
    let (domain, problem) = load(BOTH_DOMAIN, BOTH_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let tokens = Tokens::new(ctx.task);
        let plan = plan_with(ctx, &["both"]);
        assert!(tokens.deficiencies(ctx, &plan, &[], true).is_empty());
        let loose = tokens.deficiencies(ctx, &plan, &[], false);
        assert_eq!(loose.iter().map(|d| d.k).collect::<Vec<_>>(), vec![1]);
        // `x = y = a` completes the plan with no further step.
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::Tlmcut).estimate(ctx, &plan),
            0.0
        );
    });
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@TLMCUT").cost, 1);
}

#[test]
fn distinct_demands_count_twice() {
    let (domain, problem) = load(BOTH_DISTINCT_DOMAIN, BOTH_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let tokens = Tokens::new(ctx.task);
        let plan = plan_with(ctx, &["both"]);
        let strict = tokens.deficiencies(ctx, &plan, &[], true);
        assert_eq!(strict.iter().map(|d| d.k).collect::<Vec<_>>(), vec![1]);
        // One `mk` is needed, which delete relaxation cannot see.
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::LmCut).estimate(ctx, &plan),
            0.0
        );
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::Tlmcut).estimate(ctx, &plan),
            1.0
        );
    });
    // mk(b), both(a, b).
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@TLMCUT").cost, 2);
}

#[test]
fn two_uses_of_one_token_need_a_producer() {
    let (domain, problem) = load(TOKENS_DOMAIN, TOKENS_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let tokens = Tokens::new(ctx.task);
        let plan = plan_with(ctx, &["use", "use"]);
        let groups = tokens.deficiencies(ctx, &plan, &[], true);
        // Both `use` steps may still take either token; only `t` is held.
        assert_eq!(groups.iter().map(|d| d.k).collect::<Vec<_>>(), vec![1]);
        // Delete relaxation sees `have(t)` as free for both.
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::LmCut).estimate(ctx, &plan),
            0.0
        );
        assert_eq!(
            estimator(ctx, &domain, &problem, Kind::Tlmcut).estimate(ctx, &plan),
            1.0
        );
    });
    // use, make, use.
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@TLMCUT").cost, 3);
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@BLIND").cost, 3);
}

fn have_group(ctx: &Ctx, k: u32) -> Deficiency {
    let have = ctx
        .task
        .vars
        .iter()
        .position(|v| v.name.contains("have"))
        .expect("a `have` variable");
    Deficiency {
        var: have as u32,
        part: 0,
        k,
    }
}

fn schema_index(ctx: &Ctx, name: &str) -> usize {
    ctx.task
        .schemas
        .iter()
        .position(|s| s.name == name)
        .unwrap()
}

#[test]
fn partition_arithmetic() {
    let (domain, problem) = load(TOKENS_DOMAIN, TOKENS_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let tokens = Tokens::new(ctx.task);
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        let group = have_group(ctx, 3);
        let (make, double) = (schema_index(ctx, "make"), schema_index(ctx, "double"));
        assert_eq!(tokens.writes(make as u32, group.var, group.part), 1);
        assert_eq!(tokens.writes(double as u32, group.var, group.part), 2);
        let costs = vec![60; ctx.task.schemas.len()];
        let partition = token_partition(
            &tokens,
            relaxed.live(),
            &costs,
            std::slice::from_ref(&group),
        )
        .unwrap();
        // Weight min(60/1, 60/2) = 30, three times.
        assert_eq!(partition.value, 90);
        assert_eq!(partition.residual[double], 0);
        assert_eq!(partition.residual[make], 30);
        assert_eq!(partition.residual[schema_index(ctx, "use")], 60);
        assert_eq!(partition.landmarks.len(), 1);
        assert_eq!(partition.landmarks[0].1, 30);
    });
}

#[test]
fn partition_zero_cost() {
    let (domain, problem) = load(TOKENS_DOMAIN, TOKENS_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let tokens = Tokens::new(ctx.task);
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        let mut costs = vec![60; ctx.task.schemas.len()];
        costs[schema_index(ctx, "make")] = 0;
        let partition =
            token_partition(&tokens, relaxed.live(), &costs, &[have_group(ctx, 3)]).unwrap();
        assert_eq!(partition.value, 0);
        assert_eq!(partition.residual, costs);
    });
}

#[test]
fn partition_dead_without_producer() {
    let (domain, problem) = load(BOTH_DOMAIN, BOTH_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let tokens = Tokens::new(ctx.task);
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT).unwrap();
        // `r` is written only by `ghost`, which has no reachable instance.
        let ghost = &ctx.task.schemas[schema_index(ctx, "ghost")];
        let r = ghost.assigns[0].fact.var;
        assert!(!relaxed.has_producer(schema_index(ctx, "ghost") as u32));
        let costs = vec![60; ctx.task.schemas.len()];
        assert!(token_partition(
            &tokens,
            relaxed.live(),
            &costs,
            &[Deficiency {
                var: r,
                part: 0,
                k: 1
            }]
        )
        .is_none());
    });
}

#[test]
fn tlmcut_at_least_lmcut() {
    let mut stronger = 0;
    let mut compared = 0;
    for (domain, problem) in panel() {
        with_ctx(&domain, &problem, |ctx| {
            let lmcut = estimator(ctx, &domain, &problem, Kind::LmCut);
            let tlmcut = estimator(ctx, &domain, &problem, Kind::Tlmcut);
            for plan in sample_plans(ctx, 2000) {
                let (low, high) = (lmcut.estimate(ctx, &plan), tlmcut.estimate(ctx, &plan));
                assert!(high >= low, "TLMCUT {high} < LMCUT {low}");
                compared += 1;
                if high > low {
                    stronger += 1;
                }
            }
        });
    }
    assert!(compared > 1000);
    assert!(stronger > 0);
    eprintln!("TLMCUT > LMCUT on {stronger} of {compared} sampled plans");
}

// ---- Task 5: OCLP oracle ----

use super::oclp::{landmark_lp, oclp};
use super::tlmcut::bounds;

#[test]
fn landmark_lp_finds_the_optimal_partition() {
    // Cuts {a, b} and {b, c} at unit cost: taking `b` meets both. A greedy
    // partition may charge 60 or 120; the LP optimum is 60.
    let value = landmark_lp(
        &[60.0, 60.0, 60.0],
        &[
            (vec![(0, 1.0), (1, 1.0)], 1.0),
            (vec![(1, 1.0), (2, 1.0)], 1.0),
        ],
    );
    assert!((value.unwrap() - 60.0).abs() < 1e-6);
    // A counting landmark: two units from a variable worth one each.
    let value = landmark_lp(&[60.0], &[(vec![(0, 1.0)], 2.0)]);
    assert!((value.unwrap() - 120.0).abs() < 1e-6);
    // No variable can meet the landmark.
    assert!(landmark_lp(&[60.0], &[(vec![], 1.0)]).is_none());
    assert_eq!(landmark_lp(&[], &[]), Some(0.0));
}

#[test]
fn dominance_chain() {
    let mut compared = 0;
    let mut gap = 0;
    for (domain, problem) in panel() {
        with_ctx(&domain, &problem, |ctx| {
            let cuts = Cuts::new(ctx).unwrap();
            let tokens = Tokens::new(ctx.task);
            for plan in sample_plans(ctx, 1000) {
                let Some(found) = bounds(&cuts, &tokens, ctx, &plan) else {
                    continue;
                };
                assert!(found.lmcut <= found.tlmcut);
                let lp =
                    oclp(cuts.relaxed(), &tokens, &found.cuts, &found.groups).expect("feasible");
                assert!(
                    found.tlmcut as f64 <= lp + 1e-6,
                    "TLMCUT {} exceeds OCLP {lp}",
                    found.tlmcut
                );
                compared += 1;
                if (found.tlmcut as f64) < lp - 1e-6 {
                    gap += 1;
                }
            }
        });
    }
    assert!(compared > 1000);
    eprintln!("OCLP > TLMCUT on {gap} of {compared} sampled plans");
}

#[test]
fn oclp_ranks_and_solves() {
    let (domain, problem) = load(TOKENS_DOMAIN, TOKENS_PROBLEM);
    assert!(Kind::Oclp.admissible());
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@OCLP").cost, 3);
}

// ---- Task 6: optimal configuration and admissibility audit ----

use super::search::Audit;

pub(crate) fn run(
    domain: &Domain,
    problem: &Problem,
    lanes: &[&str],
    weight: f32,
    audit: Audit,
) -> (super::Outcome, super::Stats) {
    let config = super::Config {
        lanes: lanes
            .iter()
            .map(|l| super::Lane::parse(l).unwrap())
            .collect(),
        weight,
        node_limit: 300_000,
        audit,
        ..super::Config::default()
    };
    super::solve(domain, problem, &config).expect("supported")
}

#[test]
fn optimal_flag_requires_admissible_lanes() {
    let (domain, problem) = load(GRIPPER_DOMAIN, ONE_BALL);
    let optimal = |lanes: &[&str], weight: f32| {
        run(&domain, &problem, lanes, weight, Audit::Off)
            .1
            .cost_optimal
    };
    assert!(optimal(&["ZLIFO@TLMCUT"], 1.0));
    assert!(optimal(&["ZLIFO@TLMCUT", "MW-Loc@LMCUT"], 1.0));
    assert!(!optimal(&["ZLIFO@TLMCUT", "MW-Loc@TADD"], 1.0));
    assert!(!optimal(&["ZLIFO@TLMCUT"], 2.0));
    assert!(!optimal(&["ZLIFO@ADD"], 1.0));
}

/// Small tasks every admissible lane finishes in a debug build.
pub(crate) fn audit_panel() -> Vec<(Domain, Problem)> {
    vec![
        load(GRIPPER_DOMAIN, ONE_BALL),
        load(GRIPPER_DOMAIN, GRIPPER_PROBLEM),
        load(BLOCKS_DOMAIN, BLOCKS_PROBLEM),
        load(TOKENS_DOMAIN, TOKENS_PROBLEM),
        load(BOTH_DOMAIN, BOTH_PROBLEM),
        load(BOTH_DISTINCT_DOMAIN, BOTH_PROBLEM),
    ]
}

fn cost(outcome: super::Outcome) -> usize {
    match outcome {
        super::Outcome::Solved(solution) => solution.cost,
        _ => panic!("not solved"),
    }
}

/// On every ancestor of the returned plan, `cost + h` is at most the plan's
/// cost: checked inside the search, which panics otherwise.
#[test]
fn audit_passes_on_panel() {
    for (domain, problem) in audit_panel() {
        for lane in ["ZLIFO@TLMCUT", "MW-Loc@TLMCUT", "ZLIFO@LMCUT", "ZLIFO@OCLP"] {
            cost(run(&domain, &problem, &[lane], 1.0, Audit::Lane).0);
        }
        // Off the optimal path: plans an inadmissible ranking reaches, with
        // the admissible value checked against the plan found below them.
        for shadow in [Kind::Tlmcut, Kind::LmCut, Kind::Oclp] {
            for lane in ["ZLIFO@ADD", "MW-Loc@TADD", "ZLIFO@OC"] {
                cost(run(&domain, &problem, &[lane], 1.0, Audit::Shadow(shadow)).0);
            }
        }
    }
}

#[test]
#[should_panic(expected = "inadmissible")]
fn audit_catches_an_inadmissible_ranking() {
    // ADD overestimates on gripper: two goals each pay for the move.
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    run(
        &domain,
        &problem,
        &["ZLIFO@OC"],
        1.0,
        Audit::Shadow(Kind::Add),
    );
}

#[test]
fn optimal_matches_blind() {
    for (domain, problem) in audit_panel() {
        let blind = cost(run(&domain, &problem, &["ZLIFO@BLIND"], 1.0, Audit::Off).0);
        for lane in ["ZLIFO@LMCUT", "ZLIFO@TLMCUT", "MW-Loc@TLMCUT", "ZLIFO@OCLP"] {
            assert_eq!(
                cost(run(&domain, &problem, &[lane], 1.0, Audit::Off).0),
                blind,
                "{lane}"
            );
        }
    }
}

const TOKENS_DUPLICATE_GOAL: &str = "(define (problem t3) (:domain tokens)
 (:objects t a)
 (:init (token t) (job a) (have t))
 (:goal (and (have t) (have t) (done a))))";

#[test]
fn a_repeated_goal_is_one_demand() {
    let (domain, problem) = load(TOKENS_DOMAIN, TOKENS_DUPLICATE_GOAL);
    with_ctx(&domain, &problem, |ctx| {
        let tokens = Tokens::new(ctx.task);
        let plan = plan_with(ctx, &["use"]);
        // `use` ends the initial `have(t)`; the goal needs one more.
        let groups = tokens.deficiencies(ctx, &plan, &[], true);
        assert_eq!(groups.iter().map(|d| d.k).collect::<Vec<_>>(), vec![1]);
    });
    // use, make.
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@TLMCUT").cost, 2);
}

// ---- Review findings ----

/// `e(?a, ?a)` is the only way `e` changes, so `e(x, x)` looks like one
/// value of a variable over `x`; folding `e(u, v)` into it would conflate
/// atoms (found by the proof review).
const DIAGONAL_DOMAIN: &str = "(define (domain diag)
 (:predicates (e ?x ?y) (done ?x))
 (:action close :parameters (?a)
   :precondition (e ?a ?a)
   :effect (and (not (e ?a ?a)) (done ?a))))";

const DIAGONAL_PROBLEM: &str = "(define (problem pd) (:domain diag)
 (:objects u v)
 (:init (e v v) (e u v))
 (:goal (and (e u v) (done v))))";

#[test]
fn a_repeated_invariant_parameter_is_not_a_variable() {
    let (domain, problem) = load(DIAGONAL_DOMAIN, DIAGONAL_PROBLEM);
    super::tests::check_random_walks(&domain, &problem, 20, 4);
    // close(v).
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@BLIND").cost, 1);
    assert_eq!(solve_lane(&domain, &problem, "ZLIFO@TLMCUT").cost, 1);
}

// ---- Final review findings ----

/// Twelve objects and a six-parameter schema: about three million ground
/// actions, over the limit.
const WIDE_DOMAIN: &str = "(define (domain wide)
 (:predicates (o ?x) (g))
 (:action big :parameters (?a ?b ?c ?d ?e ?f)
   :precondition (and (o ?a) (o ?b) (o ?c) (o ?d) (o ?e) (o ?f))
   :effect (g)))";

const WIDE_PROBLEM: &str = "(define (problem w) (:domain wide)
 (:objects x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)
 (:init (o x1) (o x2) (o x3) (o x4) (o x5) (o x6) (o x7) (o x8) (o x9) (o x10) (o x11) (o x12))
 (:goal (and (g))))";

#[test]
fn grounding_stops_at_the_limit() {
    let (domain, problem) = load(WIDE_DOMAIN, WIDE_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let started = std::time::Instant::now();
        assert!(matches!(
            Relaxed::build(ctx, 1000),
            Err(BuildError::TooLarge { .. })
        ));
        // Stopping at the limit takes milliseconds; enumerating all three
        // million instances first takes seconds in a debug build.
        assert!(
            started.elapsed() < std::time::Duration::from_millis(500),
            "{:?}",
            started.elapsed()
        );
    });
}

#[test]
fn oversized_grounding_is_reported_before_anything_else_is_built() {
    let (domain, problem) = load(WIDE_DOMAIN, WIDE_PROBLEM);
    let config = super::Config {
        lanes: vec![super::Lane::parse("ZLIFO@TLMCUT").unwrap()],
        ..super::Config::default()
    };
    let started = std::time::Instant::now();
    let error = match super::solve(&domain, &problem, &config) {
        Err(error) => error.to_string(),
        Ok(_) => panic!("an oversized grounding must be refused"),
    };
    assert!(
        error.contains("ZLIFO@TLMCUT") && error.contains("relaxed grounding"),
        "{error}"
    );
    // The planning graph of this task is far more expensive than counting
    // to the grounding limit; it must not be built first.
    assert!(
        started.elapsed() < std::time::Duration::from_secs(6),
        "{:?}",
        started.elapsed()
    );
}

#[test]
fn an_unbound_open_condition_over_the_limit_is_dropped() {
    let (domain, problem) = load(GRIPPER_DOMAIN, ONE_BALL);
    with_ctx(&domain, &problem, |ctx| {
        let full = Cuts::new(ctx).unwrap();
        let none = Cuts::with_admit_limit(ctx, 0).unwrap();
        // `drop(ball1, roomb, ?g)`: which gripper carries the ball is open.
        let plan = first_new_step(ctx);
        let unbound: Vec<_> = plan
            .opens
            .iter()
            .filter(|open| {
                let fact = ctx.condition(&plan, open.consumer(), open.cond);
                none.relaxed()
                    .admitted(ctx, &plan, open.consumer(), fact, 0)
                    .is_none()
            })
            .collect();
        assert_eq!(unbound.len(), 1, "one open condition is over a limit of 0");
        let exact = full.evaluate(ctx, &plan, None).unwrap().value;
        let dropped = none
            .evaluate(ctx, &plan, None)
            .expect("a dropped goal does not kill the plan")
            .value;
        // pick and move with the goal; only the move without it.
        assert_eq!(exact, 2 * u64::from(SCALE));
        assert_eq!(dropped, u64::from(SCALE));
    });
}

/// The cheapest completion of `plan` by uniform-cost search over its
/// refinements (threats first, then the first open condition), or `None`
/// beyond `limit` expansions or when it has none.
pub(crate) fn optimum_below(
    ctx: &Ctx,
    domain: &Domain,
    problem: &Problem,
    plan: &Plan,
    limit: usize,
) -> Option<usize> {
    let mut heap = std::collections::BinaryHeap::new();
    let mut plans = vec![plan.clone()];
    heap.push(std::cmp::Reverse((plan.cost, 0usize)));
    let mut expanded = 0;
    while let Some(std::cmp::Reverse((cost, i))) = heap.pop() {
        let plan = plans[i].clone();
        if plan.complete() {
            if super::search::complete(ctx, domain, problem, &plan).is_some() {
                return Some(cost);
            }
            continue;
        }
        expanded += 1;
        if expanded > limit {
            return None;
        }
        let children = if let Some(threat) = crate::chain::iter(&plan.threats).next() {
            refine_threat(ctx, &plan, *threat, None)
        } else if let Some(open) = plan.opens.iter().next() {
            refine_open(ctx, &plan, *open, None)
        } else {
            Vec::new()
        };
        for (_, child) in children {
            heap.push(std::cmp::Reverse((child.cost, plans.len())));
            plans.push(child);
        }
    }
    None
}

/// Plans reached by random refinement walks of up to `depth` steps.
pub(crate) fn walk_plans(ctx: &Ctx, walks: usize, depth: usize, seed: u64) -> Vec<Plan> {
    let mut state = seed;
    let mut next = |n: usize| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % n
    };
    let mut out = Vec::new();
    for _ in 0..walks {
        let Some(mut plan) = Plan::initial(ctx) else {
            break;
        };
        for _ in 0..depth {
            out.push(plan.clone());
            let children = if let Some(threat) = crate::chain::iter(&plan.threats).next() {
                refine_threat(ctx, &plan, *threat, None)
            } else if let Some(open) = plan.opens.iter().next() {
                refine_open(ctx, &plan, *open, None)
            } else {
                Vec::new()
            };
            if children.is_empty() {
                break;
            }
            let k = next(children.len());
            plan = children.into_iter().nth(k).unwrap().1;
        }
    }
    out
}

/// Random walks that, three times in four, take a refinement adding no step
/// (a link to an existing step or the initial state) when there is one, so
/// they reach plans whose committed steps are mostly linked to each other.
fn frugal_walk_plans(ctx: &Ctx, walks: usize, depth: usize, seed: u64) -> Vec<Plan> {
    let mut state = seed;
    let mut next = |n: usize| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((state >> 33) as usize) % n
    };
    let mut out = Vec::new();
    for _ in 0..walks {
        let Some(mut plan) = Plan::initial(ctx) else {
            break;
        };
        for _ in 0..depth {
            out.push(plan.clone());
            // Threats first, then the open condition with fewest
            // refinements (as least-cost flaw selection does), ties at random.
            let children = if let Some(threat) = crate::chain::iter(&plan.threats).next() {
                refine_threat(ctx, &plan, *threat, None)
            } else {
                let mut best: Vec<Vec<(_, Plan)>> = Vec::new();
                for open in plan.opens.iter() {
                    let c = refine_open(ctx, &plan, *open, None);
                    match best.first().map(|b| b.len()) {
                        Some(n) if c.len() > n => {}
                        Some(n) if c.len() == n => best.push(c),
                        _ => best = vec![c],
                    }
                }
                if best.is_empty() {
                    Vec::new()
                } else {
                    let k = next(best.len());
                    best.swap_remove(k)
                }
            };
            if children.is_empty() {
                break;
            }
            let mut children: Vec<Plan> = children.into_iter().map(|(_, p)| p).collect();
            let cheap: Vec<usize> = (0..children.len())
                .filter(|&i| children[i].num_steps() == plan.num_steps())
                .collect();
            let k = if !cheap.is_empty() && next(4) != 0 {
                cheap[next(cheap.len())]
            } else {
                next(children.len())
            };
            plan = children.swap_remove(k);
        }
    }
    out
}

/// With alternation landmarks on, `cost + TLMCUT` never exceeds the cost of
/// the cheapest completion found by uniform-cost search, on plans on and off
/// optimal paths; and the landmarks raise the bound on some of them.
#[test]
fn alternations_are_admissible() {
    let mut checked = 0;
    let mut raised = 0;
    let mut tasks = panel();
    tasks.extend(audit_panel());
    tasks.push(load(GRIPPER_DOMAIN, SHUTTLE));
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let mut cuts = Cuts::new(ctx).unwrap();
            let tokens = Tokens::new(ctx.task);
            let mut plans = sample_plans(ctx, 300);
            plans.extend(walk_plans(ctx, 200, 12, 17));
            for plan in plans {
                cuts.alt = false;
                let before = bounds(&cuts, &tokens, ctx, &plan).map(|b| b.tlmcut);
                cuts.alt = true;
                let after = bounds(&cuts, &tokens, ctx, &plan).map(|b| b.tlmcut);
                let Some(optimum) = optimum_below(ctx, &domain, &problem, &plan, 20_000) else {
                    continue;
                };
                let after = after.expect("a plan with a completion is not dead");
                let before = before.unwrap();
                assert!(after >= before);
                assert!(
                    plan.cost as u64 * u64::from(SCALE) + after
                        <= optimum as u64 * u64::from(SCALE),
                    "cost {} + alternation TLMCUT {} exceeds optimum {optimum}",
                    plan.cost,
                    after as f64 / f64::from(SCALE)
                );
                checked += 1;
                raised += usize::from(after > before);
            }
        });
    }
    eprintln!("alternations raised TLMCUT on {raised} of {checked} plans");
    assert!(checked > 1000);
}

/// The buffered `deficiencies` agrees with the reference implementation.
#[test]
fn deficiencies_match_reference() {
    let mut tasks = panel();
    tasks.extend(audit_panel());
    let mut compared = 0;
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let tokens = Tokens::new(ctx.task);
            let mut plans = sample_plans(ctx, 500);
            plans.extend(walk_plans(ctx, 200, 15, 5));
            for plan in plans {
                for strict in [false, true] {
                    assert_eq!(
                        tokens.deficiencies(ctx, &plan, &[], strict),
                        tokens.deficiencies_reference(ctx, &plan, &[], strict)
                    );
                    compared += 1;
                }
            }
        });
    }
    assert!(compared > 1000);
}

/// With coverage landmarks on, `cost + TLMCUT` never exceeds the cheapest
/// completion found by uniform-cost search below the plan.
#[test]
fn coverage_is_admissible() {
    let mut checked = 0;
    let mut raised = 0;
    let mut tasks = panel();
    tasks.extend(audit_panel());
    tasks.push(load(GRIPPER_DOMAIN, SHUTTLE));
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let mut cuts = Cuts::new(ctx).unwrap();
            let tokens = Tokens::new(ctx.task);
            let mut plans = sample_plans(ctx, 150);
            plans.extend(walk_plans(ctx, 80, 12, 23));
            for plan in plans {
                cuts.cover = false;
                let before = bounds(&cuts, &tokens, ctx, &plan).map(|b| b.tlmcut);
                cuts.cover = true;
                let after = bounds(&cuts, &tokens, ctx, &plan).map(|b| b.tlmcut);
                let Some(optimum) = optimum_below(ctx, &domain, &problem, &plan, 20_000) else {
                    continue;
                };
                let after = after.expect("a plan with a completion is not dead");
                assert!(after >= before.unwrap());
                assert!(
                    plan.cost as u64 * u64::from(SCALE) + after
                        <= optimum as u64 * u64::from(SCALE),
                    "cost {} + coverage TLMCUT {} exceeds optimum {optimum}",
                    plan.cost,
                    after as f64 / f64::from(SCALE)
                );
                checked += 1;
                raised += usize::from(after > before.unwrap());
            }
        });
    }
    eprintln!("coverage raised TLMCUT on {raised} of {checked} plans");
    assert!(checked > 500);
}

/// `cost + OCSEQ` never exceeds the cheapest completion found by
/// uniform-cost search below the plan, and is never below `TLMCUT`.
#[test]
fn ocseq_is_admissible() {
    let mut checked = 0;
    let mut raised = 0;
    let mut tasks = panel();
    tasks.extend(audit_panel());
    tasks.push(load(GRIPPER_DOMAIN, SHUTTLE));
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let cuts = Cuts::new(ctx).unwrap();
            let tokens = Tokens::new(ctx.task);
            let mut plans = sample_plans(ctx, 150);
            plans.extend(walk_plans(ctx, 80, 12, 29));
            for plan in plans {
                let t = super::tlmcut::tlmcut(&cuts, &tokens, ctx, &plan);
                let o = super::tlmcut::ocseq(&cuts, &tokens, ctx, &plan);
                let Some(optimum) = optimum_below(ctx, &domain, &problem, &plan, 20_000) else {
                    continue;
                };
                assert!(o >= t, "OCSEQ {o} below TLMCUT {t}");
                assert!(
                    plan.cost as f32 + o <= optimum as f32 + 1e-3,
                    "cost {} + OCSEQ {o} exceeds optimum {optimum}",
                    plan.cost
                );
                checked += 1;
                raised += usize::from(o > t);
            }
        });
    }
    eprintln!("OCSEQ above TLMCUT on {raised} of {checked} plans");
    assert!(checked > 500);
}

/// The incremental net-change LP: a child's value from its parent's solved
/// LP equals the value solved from the task LP, and `cost + TLMCUT` with it
/// never exceeds the cheapest completion below the plan.
#[test]
fn seq_is_incremental_and_admissible() {
    let mut checked = 0;
    let mut raised = 0;
    let mut tasks = panel();
    tasks.extend(audit_panel());
    tasks.push(load(GRIPPER_DOMAIN, SHUTTLE));
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let mut cuts = Cuts::new(ctx).unwrap();
            cuts.seq = true;
            let plain = Cuts::new(ctx).unwrap();
            let tokens = Tokens::new(ctx.task);
            let root = Plan::initial(ctx).unwrap();
            let seq = cuts.seq_lp(ctx, &root);
            // Consecutive plans of a walk are parent and child.
            let walk = walk_plans(ctx, 60, 12, 31);
            for pair in walk.windows(2) {
                let (parent, child) = (&pair[0], &pair[1]);
                if child.num_steps() < parent.num_steps() {
                    continue;
                }
                seq.begin(cuts.relaxed(), ctx, parent);
                let warm = seq.value(cuts.relaxed(), ctx, child);
                seq.begin(cuts.relaxed(), ctx, &root);
                *seq_parent_clear(seq) = None;
                let cold = seq.value(cuts.relaxed(), ctx, child);
                match (warm, cold) {
                    (Some(w), Some(c)) if w.is_finite() && c.is_finite() => {
                        assert!(
                            (w - c).abs() <= 1e-6 * c.abs().max(1.0),
                            "warm {w} cold {c}"
                        )
                    }
                    (w, c) => assert_eq!(w.map(f64::is_finite), c.map(f64::is_finite)),
                }
                let t = super::tlmcut::tlmcut(&plain, &tokens, ctx, child);
                let h = super::tlmcut::tlmcut(&cuts, &tokens, ctx, child);
                let Some(optimum) = optimum_below(ctx, &domain, &problem, child, 20_000) else {
                    continue;
                };
                assert!(h >= t);
                assert!(
                    child.cost as f32 + h <= optimum as f32 + 1e-3,
                    "cost {} + SEQ {h} exceeds optimum {optimum}",
                    child.cost
                );
                checked += 1;
                raised += usize::from(h > t);
            }
        });
    }
    eprintln!("SEQ above TLMCUT on {raised} of {checked} plans");
    assert!(checked > 300);
}

/// Organic-synthesis-split in miniature: `start` takes the lock and makes
/// the product at once, `mid` and `finish` give the lock back, and `use`
/// reads the product and the lock without deleting either; the goal wants
/// the lock back (as `procnone`). Net change gives a committed `use` nothing
/// (prevail conditions); the producer row for `bonded(?x)` forces `start`
/// and, through the lock's row, the whole chain.
const CHAIN_DOMAIN: &str = "(define (domain chain)
 (:requirements :strips)
 (:predicates (lock) (s2) (s3) (item ?x) (bonded ?x) (done ?x))
 (:action start :parameters (?x) :precondition (and (lock) (item ?x))
   :effect (and (not (lock)) (s2) (bonded ?x)))
 (:action mid :parameters () :precondition (s2) :effect (and (not (s2)) (s3)))
 (:action finish :parameters () :precondition (s3) :effect (and (not (s3)) (lock)))
 (:action use :parameters (?x) :precondition (and (lock) (bonded ?x))
   :effect (done ?x)))";

const CHAIN_PROBLEM: &str = "(define (problem chain2) (:domain chain)
 (:objects a b)
 (:init (lock) (item a) (item b))
 (:goal (and (done a) (done b) (lock))))";

/// As [`seq_is_incremental_and_admissible`], with producer rows for
/// committed steps' conditions (`POTOROO_LFDR_SEQ_COND`): warm equals cold
/// (a child's rows imply its parent's), never below plain `SEQ`, and
/// admissible.
#[test]
fn seq_cond_is_incremental_and_admissible() {
    let mut checked = 0;
    let mut raised = 0;
    let mut tasks = panel();
    tasks.extend(audit_panel());
    tasks.push(load(GRIPPER_DOMAIN, SHUTTLE));
    tasks.push(load(CHAIN_DOMAIN, CHAIN_PROBLEM));
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let mut cuts = Cuts::new(ctx).unwrap();
            cuts.seq = true;
            cuts.seq_cond = true;
            let mut plain = Cuts::new(ctx).unwrap();
            plain.seq = true;
            let tokens = Tokens::new(ctx.task);
            let root = Plan::initial(ctx).unwrap();
            let seq = cuts.seq_lp(ctx, &root);
            let walk = walk_plans(ctx, 60, 12, 37);
            for pair in walk.windows(2) {
                let (parent, child) = (&pair[0], &pair[1]);
                if child.num_steps() < parent.num_steps() {
                    continue;
                }
                seq.begin(cuts.relaxed(), ctx, parent);
                let warm = seq.value(cuts.relaxed(), ctx, child);
                seq.begin(cuts.relaxed(), ctx, &root);
                *seq_parent_clear(seq) = None;
                let cold = seq.value(cuts.relaxed(), ctx, child);
                match (warm, cold) {
                    (Some(w), Some(c)) if w.is_finite() && c.is_finite() => {
                        assert!(
                            (w - c).abs() <= 1e-6 * c.abs().max(1.0),
                            "warm {w} cold {c}"
                        )
                    }
                    (w, c) => assert_eq!(w.map(f64::is_finite), c.map(f64::is_finite)),
                }
                let t = super::tlmcut::tlmcut(&plain, &tokens, ctx, child);
                let h = super::tlmcut::tlmcut(&cuts, &tokens, ctx, child);
                let Some(optimum) = optimum_below(ctx, &domain, &problem, child, 20_000) else {
                    continue;
                };
                assert!(h >= t, "SEQ_COND {h} below SEQ {t}");
                assert!(
                    child.cost as f32 + h <= optimum as f32 + 1e-3,
                    "cost {} + SEQ_COND {h} exceeds optimum {optimum}",
                    child.cost
                );
                checked += 1;
                raised += usize::from(h > t);
            }
        });
    }
    eprintln!("SEQ_COND above SEQ on {raised} of {checked} plans");
    assert!(checked > 300);
    assert!(raised > 0, "the chain task exercises no producer row");
}

fn seq_parent_clear(
    seq: &super::oclp::SeqLp,
) -> std::cell::RefMut<'_, Option<std::rc::Rc<microlp::Solution>>> {
    seq.parent_mut()
}

/// LP bounds round up to whole costs, but solver residue near zero (a plan's
/// LP value less its cost) is not a unit (found by a screen: h = 1 on plans
/// with h = 0 gave suboptimal plans on pegsol and nomystery).
#[test]
fn lp_rounding_absorbs_solver_residue() {
    use super::tlmcut::lp_ceil;
    let unit = f64::from(SCALE);
    assert_eq!(lp_ceil(0.0), 0.0);
    assert_eq!(lp_ceil(1e-13), 0.0);
    assert_eq!(lp_ceil(unit * 1e-9), 0.0);
    assert_eq!(lp_ceil(unit), 1.0);
    assert_eq!(lp_ceil(unit * (1.0 + 1e-12)), 1.0);
    assert_eq!(lp_ceil(unit * 1.5), 2.0);
    assert_eq!(lp_ceil(-1e-12), 0.0);
}

/// `add_constraint_bordered` (the vendored microlp's row addition without a
/// refactorisation, used by `SEQ`) reaches the optimum `add_constraint`
/// reaches, row after row, on random covering LPs shaped like `SEQ`'s
/// (non-negative costs, `>=` rows, mixed-sign net rows).
#[test]
fn bordered_rows_match_refactorised_rows() {
    use microlp::{ComparisonOp, LinearExpr, OptimizationDirection, Problem};
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };
    let mut checked = 0;
    for _ in 0..200 {
        let n = 5 + next(60) as usize;
        let mut problem = Problem::new(OptimizationDirection::Minimize);
        let vars: Vec<_> = (0..n)
            .map(|_| problem.add_var(1.0 + next(3) as f64, (0.0, f64::INFINITY)))
            .collect();
        for _ in 0..next(2 * n as u64) {
            let mut terms: Vec<(usize, f64)> = Vec::new();
            for _ in 0..1 + next(4) {
                let v = next(n as u64) as usize;
                if terms.iter().all(|t| t.0 != v) {
                    terms.push((v, if next(3) == 0 { -1.0 } else { 1.0 }));
                }
            }
            let bound = next(3) as f64 - 1.0;
            let expr: LinearExpr = terms.iter().map(|&(v, c)| (vars[v], c)).collect();
            problem.add_constraint(expr, ComparisonOp::Ge, bound);
        }
        let Ok(root) = problem.solve() else { continue };
        let (mut old, mut new) = (Some(root.clone()), Some(root));
        for _ in 0..1 + next(40) {
            let mut terms: Vec<usize> = (0..1 + next(8)).map(|_| next(n as u64) as usize).collect();
            terms.sort_unstable();
            terms.dedup();
            let bound = 1.0 + next(3) as f64;
            let expr = || -> LinearExpr { terms.iter().map(|&v| (vars[v], 1.0)).collect() };
            old = old.and_then(|s| s.add_constraint(expr(), ComparisonOp::Ge, bound).ok());
            new = new.and_then(|s| {
                s.add_constraint_bordered(expr(), ComparisonOp::Ge, bound)
                    .ok()
            });
            match (&old, &new) {
                (Some(a), Some(b)) => {
                    assert!(
                        (a.objective() - b.objective()).abs() < 1e-7,
                        "{} vs {}",
                        a.objective(),
                        b.objective()
                    );
                    checked += 1;
                }
                (None, None) => break,
                _ => panic!("feasibility differs"),
            }
        }
    }
    assert!(checked > 1000, "{checked}");
}

/// Two grippers, four balls: two round trips (optimum 11).
const TWO_TRIPS: &str = "(define (problem g4) (:domain gripper-strips)
 (:objects rooma roomb ball1 ball2 ball3 ball4 left right)
 (:init (room rooma) (room roomb) (ball ball1) (ball ball2) (ball ball3) (ball ball4)
   (gripper left) (gripper right) (at-robby rooma) (free left) (free right)
   (at ball1 rooma) (at ball2 rooma) (at ball3 rooma) (at ball4 rooma))
 (:goal (and (at ball1 roomb) (at ball2 roomb) (at ball3 roomb) (at ball4 roomb))))";

/// The projection bound and the instance-change deficit never exceed the
/// cost of the cheapest completion found by uniform-cost search, on plans
/// sampled breadth-first and by deep random walks; and each raises the
/// bound above `TLMCUT` on some. Slow (about ten minutes in release), so
/// ignored by default:
///
/// ```text
/// cargo test --release --lib projection_and_deficit_are_admissible -- --ignored --nocapture
/// ```
#[test]
#[ignore]
fn projection_and_deficit_are_admissible() {
    let mut checked = 0;
    let mut raised = [0usize; 2];
    let mut tasks = panel();
    tasks.extend(audit_panel());
    tasks.push(load(GRIPPER_DOMAIN, SHUTTLE));
    tasks.push(load(GRIPPER_DOMAIN, TWO_TRIPS));
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let cuts = Cuts::new(ctx).unwrap();
            let tokens = Tokens::new(ctx.task);
            let projection = super::proj::Projection::new(2);
            let deficit = super::proj::Deficit::new(ctx);
            let mut plans = sample_plans(ctx, 150);
            plans.extend(walk_plans(ctx, 120, 30, 23));
            for plan in plans {
                if plan.complete() {
                    continue;
                }
                let Some(optimum) = optimum_below(ctx, &domain, &problem, &plan, 4_000) else {
                    continue;
                };
                let tl = bounds(&cuts, &tokens, ctx, &plan)
                    .map_or(0.0, |b| b.tlmcut as f32 / SCALE as f32);
                for (k, h) in [projection.bound(ctx, &plan), deficit.bound(ctx, &plan)]
                    .into_iter()
                    .enumerate()
                {
                    assert!(
                        plan.cost as f32 + h <= optimum as f32 + 1e-4,
                        "bound {k}: cost {} + {h} exceeds optimum {optimum}",
                        plan.cost
                    );
                    raised[k] += usize::from(h > tl + 1e-4);
                }
                checked += 1;
            }
        });
    }
    eprintln!(
        "projection raised TLMCUT on {} and deficit on {} of {checked} plans",
        raised[0], raised[1]
    );
    assert!(checked > 500, "{checked}");
    assert!(raised[0] > 0);
}

const MICONIC_DOMAIN: &str = "(define (domain miconic)
 (:requirements :strips)
 (:types passenger floor)
 (:predicates (origin ?p - passenger ?f - floor) (destin ?p - passenger ?f - floor)
   (above ?f1 - floor ?f2 - floor) (boarded ?p - passenger) (served ?p - passenger)
   (lift-at ?f - floor))
 (:action board :parameters (?f - floor ?p - passenger)
   :precondition (and (lift-at ?f) (origin ?p ?f)) :effect (boarded ?p))
 (:action depart :parameters (?f - floor ?p - passenger)
   :precondition (and (lift-at ?f) (destin ?p ?f) (boarded ?p))
   :effect (and (not (boarded ?p)) (served ?p)))
 (:action up :parameters (?f1 - floor ?f2 - floor)
   :precondition (and (lift-at ?f1) (above ?f1 ?f2))
   :effect (and (lift-at ?f2) (not (lift-at ?f1))))
 (:action down :parameters (?f1 - floor ?f2 - floor)
   :precondition (and (lift-at ?f1) (above ?f2 ?f1))
   :effect (and (lift-at ?f2) (not (lift-at ?f1)))))";

/// Three floors: a goes f1 -> f0 (the start floor is visited again), b and
/// c go f2 -> f1 and f1 -> f2 (a cycle). Optimum 10: six board/depart steps
/// and four moves, where the floors alone suggest two.
const MICONIC_CYCLE: &str = "(define (problem m3) (:domain miconic)
 (:objects a b c - passenger f0 f1 f2 - floor)
 (:init (above f0 f1) (above f0 f2) (above f1 f2)
   (origin a f1) (destin a f0) (origin b f2) (destin b f1) (origin c f1) (destin c f2)
   (lift-at f0))
 (:goal (and (served a) (served b) (served c))))";

/// The visit bound (both variants) never exceeds the cost of the cheapest
/// completion found by uniform-cost search, on sampled and random-walk
/// plans of the panel, the gripper shuttles and a small miconic task; and
/// the matching variant raises the bound above `TLMCUT` on some. Ignored by
/// default (slow):
///
/// ```text
/// cargo test --release --lib visit_bound_is_admissible -- --ignored --nocapture
/// ```
#[test]
#[ignore]
fn visit_bound_is_admissible() {
    let mut checked = 0;
    let mut raised = [0usize; 2];
    let mut tasks = panel();
    tasks.extend(audit_panel());
    tasks.push(load(GRIPPER_DOMAIN, SHUTTLE));
    tasks.push(load(GRIPPER_DOMAIN, TWO_TRIPS));
    tasks.push(load(MICONIC_DOMAIN, MICONIC_CYCLE));
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            let cuts = Cuts::new(ctx).unwrap();
            let tokens = Tokens::new(ctx.task);
            let visits = [
                super::visits::Visits::with_matching(ctx, false),
                super::visits::Visits::with_matching(ctx, true),
            ];
            let mut plans = sample_plans(ctx, 150);
            plans.extend(walk_plans(ctx, 100, 30, 23));
            plans.extend(frugal_walk_plans(ctx, 200, 40, 29));
            for plan in plans {
                if plan.complete() {
                    continue;
                }
                // Skip plans the bounds give nothing on (most), before the
                // costly optimum search.
                if visits.iter().all(|v| v.bound(ctx, &plan) == 0.0) {
                    continue;
                }
                let Some(optimum) = optimum_below(ctx, &domain, &problem, &plan, 4_000) else {
                    continue;
                };
                let tl = bounds(&cuts, &tokens, ctx, &plan)
                    .map_or(0.0, |b| b.tlmcut as f32 / SCALE as f32);
                for (k, v) in visits.iter().enumerate() {
                    let h = v.bound(ctx, &plan);
                    assert!(
                        plan.cost as f32 + h <= optimum as f32 + 1e-4,
                        "visits {k}: cost {} + {h} exceeds optimum {optimum}",
                        plan.cost
                    );
                    raised[k] += usize::from(h > tl + 1e-4);
                }
                checked += 1;
            }
        });
    }
    eprintln!(
        "visits raised TLMCUT on {} (subtract) and {} (matching) of {checked} plans with a positive bound",
        raised[0], raised[1]
    );
    assert!(checked > 100, "{checked}");
    assert!(raised[1] > 0);
}
