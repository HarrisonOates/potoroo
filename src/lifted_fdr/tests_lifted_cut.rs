//! Tests for the static atom table and the lifted LM-cut built on it.
use super::atoms::AtomTable;
use super::plan::Ctx;
use super::relaxed::{GroundFact, Relaxed, GROUND_LIMIT, SCALE};
use super::tests::load;
use super::tests_tlmcut::{panel, with_ctx, GRIPPER_DOMAIN, GRIPPER_PROBLEM};
use crate::domain::Domain;
use crate::formula::Atom;
use crate::problem::Problem;
use crate::terms::Term;

/// The ground fact `predicate(objects)` of a task.
fn fact(ctx: &Ctx, domain: &Domain, predicate: &str, objects: &[&str]) -> GroundFact {
    let predicate = domain
        .predicates
        .find_predicate(predicate)
        .expect("predicate");
    let terms = objects
        .iter()
        .map(|name| {
            Term::Object(
                ctx.types
                    .objects
                    .find_object(Some(ctx.types.constants), name)
                    .expect("object"),
            )
        })
        .collect();
    let lifted = ctx.task.fact_of(&Atom { predicate, terms });
    let super::task::LValue::Part { part, args } = lifted.value else {
        unreachable!()
    };
    GroundFact {
        var: lifted.var,
        inv: lifted.inv.iter().map(|t| t.as_object()).collect(),
        value: Some((part, args.iter().map(|t| t.as_object()).collect())),
    }
}

#[test]
fn atom_table_gripper_values() {
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let t = AtomTable::build(ctx).unwrap();
        assert_eq!(
            t.hmax_of(&fact(ctx, &domain, "at-robby", &["roomb"])),
            Some(SCALE)
        );
        assert_eq!(
            t.hmax_of(&fact(ctx, &domain, "at", &["ball1", "roomb"])),
            Some(2 * SCALE)
        );
        assert_eq!(
            t.hadd_of(&fact(ctx, &domain, "at", &["ball1", "roomb"])),
            Some(3 * SCALE)
        );
        assert!(t.live().iter().all(|&l| l));
    });
}

#[test]
fn atom_table_matches_ground_hmax() {
    for (domain, problem) in panel() {
        with_ctx(&domain, &problem, |ctx| {
            let t = AtomTable::build(ctx).unwrap();
            let relaxed = Relaxed::build_with(ctx, GROUND_LIMIT, false).unwrap();
            let ws = relaxed.task.workspace(&relaxed.initial, &relaxed.costs);
            assert_eq!(t.num_atoms(), relaxed.num_facts());
            for schema in 0..ctx.task.schemas.len() {
                assert_eq!(
                    t.live()[schema],
                    relaxed.has_producer(schema as u32),
                    "schema {schema}"
                );
            }
            for id in 1..=relaxed.num_facts() {
                let g = relaxed.fact(id).unwrap();
                assert_eq!(t.hmax_of(g), Some(ws.fact_cost(id)), "{g:?}");
                assert!(t.hadd_of(g).unwrap() >= ws.fact_cost(id));
            }
        });
    }
}

/// A domain built to exercise what the decomposed build treats specially:
/// negated statics, equalities and inequalities, variable-free filters, a
/// `none` condition over constants, several heads per schema, a `none`
/// write overridden on other instance variables, and a schema (`open`) that
/// only a seeded `gate` makes reachable (`close` makes `gate` fluent).
const COVER_DOMAIN: &str = "(define (domain cover)
 (:requirements :strips :equality :negative-preconditions)
 (:constants k)
 (:predicates (obj ?x) (link ?x ?y) (p ?x) (at ?x ?y) (q ?x ?y) (done) (gate) (r ?x))
 (:action swap :parameters (?a ?b)
   :precondition (and (obj ?a) (obj ?b) (p ?a) (not (= ?a ?b)) (not (link ?a ?b)))
   :effect (and (not (p ?a)) (p ?b)))
 (:action tie :parameters (?a ?b)
   :precondition (and (obj ?a) (link ?a ?b) (= ?b k) (not (q ?a ?b)))
   :effect (and (q ?a ?b) (done)))
 (:action fix :parameters (?a)
   :precondition (and (obj ?a) (not (link k k)) (not (= k ?a)) (not (q k k)) (p ?a))
   :effect (and (r ?a) (q ?a ?a)))
 (:action move :parameters (?x ?from ?to)
   :precondition (and (at ?x ?from) (link ?from ?to) (not (= ?from ?to)))
   :effect (and (not (at ?x ?from)) (at ?x ?to) (p ?to)))
 (:action close :parameters ()
   :precondition (gate)
   :effect (not (gate)))
 (:action open :parameters (?x)
   :precondition (and (gate) (obj ?x))
   :effect (and (r ?x) (at ?x k))))";

const COVER_PROBLEM: &str = "(define (problem c1) (:domain cover)
 (:objects a b c)
 (:init (obj a) (obj b) (obj c) (obj k) (link a b) (link b c) (link c k) (p a) (at a a))
 (:goal (and (done) (r c))))";

/// Small tasks from the frontier panel (IPC data-network, parking and
/// hiking, problem 1): negated fluents, (in)equalities, large statics.
fn frontier_samples() -> Vec<(Domain, Problem)> {
    vec![
        load(
            include_str!("../../tests/testdata/atom-table/data-network-domain.pddl"),
            include_str!("../../tests/testdata/atom-table/data-network-p01.pddl"),
        ),
        load(
            include_str!("../../tests/testdata/atom-table/parking-domain.pddl"),
            include_str!("../../tests/testdata/atom-table/parking-p01.pddl"),
        ),
        load(
            include_str!("../../tests/testdata/atom-table/hiking-domain.pddl"),
            include_str!("../../tests/testdata/atom-table/hiking-p01.pddl"),
        ),
    ]
}

/// Seeds that reach beyond the initial state: each reached value atom
/// with its last object replaced by every object (as a class wildcard
/// would), most of them unreachable from the initial state.
fn wild_seeds(ctx: &Ctx, table: &AtomTable) -> Vec<GroundFact> {
    let mut out = Vec::new();
    for (fact, _, _) in table.snapshot() {
        if fact.value.is_none() {
            continue;
        }
        for o in 0..ctx.num_objects as u32 {
            let mut f = fact.clone();
            if let Some(last) = f.value.as_mut().and_then(|v| v.1.last_mut()) {
                *last = crate::terms::Object(o);
            } else if let Some(last) = f.inv.last_mut() {
                *last = crate::terms::Object(o);
            }
            if f != fact {
                out.push(f);
            }
        }
    }
    out.sort_by(|a, b| (a.var, &a.inv, &a.value).cmp(&(b.var, &b.inv, &b.value)));
    out.dedup();
    out
}

/// The decomposed build equals the joined build on `ctx`, unseeded and
/// under `extra` seeds; returns (atoms, live schemas) of the seeded table.
fn assert_same_tables(ctx: &Ctx, name: &str, extra: &[GroundFact]) -> (usize, usize) {
    let new = AtomTable::build(ctx).unwrap();
    let old = AtomTable::build_joined(ctx).unwrap();
    assert_eq!(new.snapshot(), old.snapshot(), "{name}");
    assert_eq!(new.num_atoms(), old.num_atoms(), "{name}");
    assert_eq!(new.live(), old.live(), "{name}");
    for (fact, _, _) in old.snapshot() {
        assert_eq!(new.hmax_of(&fact), old.hmax_of(&fact));
        assert_eq!(new.hadd_of(&fact), old.hadd_of(&fact));
    }
    let new = AtomTable::build_with(ctx, extra).unwrap();
    let old = AtomTable::build_joined_with(ctx, extra).unwrap();
    assert_eq!(new.snapshot(), old.snapshot(), "{name} seeded");
    assert_eq!(new.live(), old.live(), "{name} seeded");
    (old.num_atoms(), old.live().iter().filter(|&&l| l).count())
}

/// The decomposed Datalog build reaches the same atoms at the same costs,
/// and the same live schemas, as the join that enumerates action instances,
/// with and without seeds that make new atoms and schemas reachable.
#[test]
fn decomposed_table_matches_join_table() {
    let mut tasks = panel();
    tasks.extend(super::tests_tlmcut::audit_panel());
    tasks.extend(frontier_samples());
    tasks.push(load(COVER_DOMAIN, COVER_PROBLEM));
    let mut coverage = [0usize; 7];
    let mut grown = 0;
    for (domain, problem) in tasks {
        with_ctx(&domain, &problem, |ctx| {
            for (c, n) in coverage.iter_mut().zip(AtomTable::coverage(ctx)) {
                *c += n;
            }
            let base = AtomTable::build_joined(ctx).unwrap();
            let base_live = base.live().iter().filter(|&&l| l).count();
            // Every third reached atom free: costs drop, nothing new.
            let thirds: Vec<GroundFact> = base
                .snapshot()
                .into_iter()
                .step_by(3)
                .map(|a| a.0)
                .collect();
            assert_same_tables(ctx, &domain.name, &thirds);
            // Wildcard-like seeds: new atoms and schemas become reachable.
            let (atoms, live) = assert_same_tables(ctx, &domain.name, &wild_seeds(ctx, &base));
            assert!(live >= base_live);
            grown += usize::from(atoms > base.num_atoms());
        });
    }
    // New schemas (the panel's are all live already): the cover task's
    // `open` is reachable only from a seeded `gate`.
    let (domain, problem) = load(COVER_DOMAIN, COVER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let base = AtomTable::build_joined(ctx).unwrap();
        let open = ctx
            .task
            .schemas
            .iter()
            .position(|s| s.name == "open")
            .unwrap();
        assert!(!base.live()[open]);
        let gate = domain.predicates.find_predicate("gate").unwrap();
        let lifted = ctx.task.fact_of(&Atom {
            predicate: gate,
            terms: vec![],
        });
        let super::task::LValue::Part { part, .. } = lifted.value else {
            unreachable!()
        };
        let seed = GroundFact {
            var: lifted.var,
            inv: vec![],
            value: Some((part, vec![])),
        };
        let seeded = AtomTable::build_with(ctx, std::slice::from_ref(&seed)).unwrap();
        assert!(seeded.live()[open]);
        assert!(seeded.num_atoms() > base.num_atoms());
        assert_same_tables(ctx, "cover gate", &[seed]);
    });
    eprintln!("coverage {coverage:?}, wildcard seeds reached new atoms on {grown} tasks");
    assert!(
        coverage.iter().all(|&c| c > 0),
        "uncovered construct: {coverage:?}"
    );
    assert!(grown > 0);
}

/// [`decomposed_table_matches_join_table`] on every frontier-panel task
/// (`investigation/lifted-fdr-tlmcut/frontier-panel.json`). Needs the
/// benchmark suite, at `$POTOROO_SUITE` or
/// `~/Documents/Github/autoscale-unitcost/optimal`. Run with
/// `cargo test --release --lib lifted_fdr::tests_lifted_cut::decomposed_table_matches_on_frontier_panel -- --ignored --nocapture`.
#[test]
#[ignore = "needs the benchmark suite; minutes"]
fn decomposed_table_matches_on_frontier_panel() {
    let suite = std::env::var("POTOROO_SUITE").unwrap_or_else(|_| {
        format!(
            "{}/Documents/Github/autoscale-unitcost/optimal",
            std::env::var("HOME").unwrap()
        )
    });
    let panel = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/investigation/lifted-fdr-tlmcut/frontier-panel.json"
    ))
    .unwrap();
    let mut names: Vec<(String, String)> = Vec::new();
    // Entries are `["domain", "problem", ...]`.
    for entry in panel.split('[').skip(2) {
        let fields: Vec<&str> = entry.split('"').collect();
        if fields.len() >= 4 {
            names.push((fields[1].to_string(), fields[3].to_string()));
        }
    }
    assert!(names.len() > 100, "{} tasks", names.len());
    for (d, p) in &names {
        let dir = format!("{suite}/{d}");
        let mut domain_file = format!("{dir}/domain-{p}.pddl");
        if !std::path::Path::new(&domain_file).exists() {
            domain_file = format!("{dir}/domain.pddl");
        }
        let (domain, problem) = load(
            &std::fs::read_to_string(&domain_file).unwrap(),
            &std::fs::read_to_string(format!("{dir}/{p}.pddl")).unwrap(),
        );
        with_ctx(&domain, &problem, |ctx| {
            let base = AtomTable::build_joined(ctx).unwrap();
            let thirds: Vec<GroundFact> = base
                .snapshot()
                .into_iter()
                .step_by(3)
                .map(|a| a.0)
                .collect();
            let (atoms, _) = assert_same_tables(ctx, &format!("{d} {p}"), &thirds);
            let wild = wild_seeds(ctx, &base);
            let grown = if wild.len() <= 20_000 {
                assert_same_tables(ctx, &format!("{d} {p} wild"), &wild)
                    .0
                    .to_string()
            } else {
                "skipped".to_string()
            };
            eprintln!(
                "{d} {p}: identical, {atoms} atoms, {} wild seeds -> {grown} atoms",
                wild.len()
            );
        });
    }
    eprintln!("{} frontier-panel tasks identical", names.len());
}

#[test]
fn min_over_respects_bindings() {
    use super::plan::Plan;
    let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
    with_ctx(&domain, &problem, |ctx| {
        let t = AtomTable::build(ctx).unwrap();
        // The root's goal is ground: its min is its own h^max / h^add.
        let root = Plan::initial(ctx).unwrap();
        let open = *root.opens.iter().next().unwrap();
        let goal = ctx.condition(&root, open.consumer(), open.cond);
        assert_eq!(
            t.min_over(ctx, &root, open.consumer(), goal, false),
            Some(2 * SCALE)
        );
        assert_eq!(
            t.min_over(ctx, &root, open.consumer(), goal, true),
            Some(3 * SCALE)
        );
        // `drop(ball1, roomb, ?g)` needs `carry(ball1, ?g)`: one pick, either gripper.
        let child = super::tests_tlmcut::first_new_step(ctx);
        for open in child.opens.iter().filter(|o| o.consumer() == 1) {
            let fact = ctx.condition(&child, 1, open.cond);
            assert!(t.min_over(ctx, &child, 1, fact, false).is_some());
        }
    });
}

mod unification {
    use super::super::lterm::{canonical, may_unify, subsumes, LAtom, LTerm, Scope};
    use super::super::objset::ObjSet;
    use super::super::plan::{Ctx, Plan};
    use super::super::tests::load;
    use super::super::tests_tlmcut::{first_new_step, with_ctx, GRIPPER_DOMAIN, GRIPPER_PROBLEM};
    use crate::terms::{Object, Term, Variable};

    fn obj(ctx: &Ctx, name: &str) -> Object {
        ctx.types
            .objects
            .find_object(Some(ctx.types.constants), name)
            .expect("object")
    }

    fn set(objects: &[Object]) -> ObjSet {
        objects.iter().copied().collect()
    }

    fn p(args: &[LTerm]) -> LAtom {
        LAtom {
            var: 0,
            part: None,
            args: args.to_vec(),
        }
    }

    /// More than 65,536 fresh variables in one scope keep distinct indices
    /// and domains (the index used to be a `u16` and wrapped).
    #[test]
    fn fresh_variables_past_u16_keep_distinct_domains() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = Plan::initial(ctx).unwrap();
            let mut scope = Scope::new(ctx, &plan);
            let (first, last) = (obj(ctx, "rooma"), obj(ctx, "roomb"));
            let a = scope.new_fresh(set(&[first]));
            for _ in 0..70_000 {
                scope.new_fresh(set(&[last]));
            }
            let z = scope.new_fresh(set(&[last]));
            assert_eq!(a, LTerm::Fresh(0));
            assert_eq!(z, LTerm::Fresh(70_001));
            assert_ne!(a, z);
            assert_eq!(scope.domain(a).single(), Some(first));
            assert_eq!(scope.domain(z).single(), Some(last));
            assert_eq!(scope.domain(LTerm::Fresh(65_536)).single(), Some(last));
        });
    }

    /// A plan whose step 2 has one unbound class per domain (variables
    /// `0..n`), optionally with the first two kept apart.
    fn with_classes(ctx: &Ctx, domains: &[ObjSet], apart: bool) -> (Plan, Vec<LTerm>) {
        let mut plan = first_new_step(ctx);
        plan.bindings.add_step(0, 0, domains.iter().cloned());
        if apart {
            let (a, b) = (Term::Variable(Variable(0)), Term::Variable(Variable(1)));
            plan.bindings = plan
                .bindings
                .add(&[(a, 2, b, 2, false)])
                .expect("kept apart");
        }
        let classes = (0..domains.len())
            .map(|i| LTerm::Class(plan.bindings.class(Variable(i as u32), 2)))
            .collect();
        (plan, classes)
    }

    #[test]
    fn fresh_unifies_with_object() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = first_new_step(ctx);
            let (o1, o2) = (obj(ctx, "ball1"), obj(ctx, "ball2"));
            let mut scope = Scope::new(ctx, &plan);
            let x = scope.new_fresh(set(&[o1, o2]));
            assert!(may_unify(&scope, &p(&[x]), &p(&[LTerm::Obj(o1)])));
            assert!(subsumes(&scope, &p(&[x]), &p(&[LTerm::Obj(o1)])));
            assert!(!subsumes(&scope, &p(&[LTerm::Obj(o1)]), &p(&[x])));
        });
    }

    #[test]
    fn type_domains_block_unification() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = first_new_step(ctx);
            let mut scope = Scope::new(ctx, &plan);
            let x = scope.new_fresh(set(&[obj(ctx, "rooma"), obj(ctx, "roomb")]));
            assert!(!may_unify(
                &scope,
                &p(&[x]),
                &p(&[LTerm::Obj(obj(ctx, "ball1"))])
            ));
            assert!(may_unify(
                &scope,
                &p(&[x]),
                &p(&[LTerm::Obj(obj(ctx, "roomb"))])
            ));
        });
    }

    #[test]
    fn unbound_class_is_a_constant_for_subsumption() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let (o1, o2) = (obj(ctx, "ball1"), obj(ctx, "ball2"));
            let (plan, k) = with_classes(ctx, &[set(&[o1, o2])], false);
            let scope = Scope::new(ctx, &plan);
            let o = LTerm::Obj(o1);
            assert!(may_unify(&scope, &p(&[k[0]]), &p(&[o])));
            assert!(!subsumes(&scope, &p(&[k[0]]), &p(&[o])));
            assert!(!subsumes(&scope, &p(&[o]), &p(&[k[0]])));
            assert!(subsumes(&scope, &p(&[k[0]]), &p(&[k[0]])));
        });
    }

    #[test]
    fn bound_class_equals_its_object() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let (o1, o2) = (obj(ctx, "ball1"), obj(ctx, "ball2"));
            let (mut plan, k) = with_classes(ctx, &[set(&[o1, o2])], false);
            let LTerm::Class(c) = k[0] else {
                unreachable!()
            };
            plan.bindings = plan.bindings.bind(c, o1).expect("bind");
            let scope = Scope::new(ctx, &plan);
            let o = LTerm::Obj(o1);
            assert!(subsumes(&scope, &p(&[k[0]]), &p(&[o])));
            assert!(subsumes(&scope, &p(&[o]), &p(&[k[0]])));
            assert!(may_unify(&scope, &p(&[k[0]]), &p(&[o])));
            assert!(!may_unify(&scope, &p(&[k[0]]), &p(&[LTerm::Obj(o2)])));
        });
    }

    #[test]
    fn kept_apart_classes_do_not_unify() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let both = set(&[obj(ctx, "ball1"), obj(ctx, "ball2")]);
            let (plan, k) = with_classes(ctx, &[both.clone(), both.clone()], true);
            let mut scope = Scope::new(ctx, &plan);
            let x = scope.new_fresh(both);
            assert!(!may_unify(&scope, &p(&[k[0], k[1]]), &p(&[x, x])));
            let (plan, k) = with_classes(
                ctx,
                &[scope.fresh[0].clone(), scope.fresh[0].clone()],
                false,
            );
            let scope2 = Scope {
                ctx,
                plan: &plan,
                fresh: scope.fresh.clone(),
            };
            assert!(may_unify(&scope2, &p(&[k[0], k[1]]), &p(&[x, x])));
        });
    }

    #[test]
    fn repeated_fresh_variable() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = first_new_step(ctx);
            let (o1, o2) = (obj(ctx, "ball1"), obj(ctx, "ball2"));
            let mut scope = Scope::new(ctx, &plan);
            let dom = set(&[o1, o2]);
            let (x, y, z) = (
                scope.new_fresh(dom.clone()),
                scope.new_fresh(dom.clone()),
                scope.new_fresh(dom),
            );
            assert!(!may_unify(
                &scope,
                &p(&[x, x]),
                &p(&[LTerm::Obj(o1), LTerm::Obj(o2)])
            ));
            assert!(subsumes(&scope, &p(&[x, y]), &p(&[z, z])));
            assert!(!subsumes(&scope, &p(&[z, z]), &p(&[x, y])));
        });
    }

    #[test]
    fn canonical_renames_fresh() {
        let f = |i| LTerm::Fresh(i);
        let a = canonical(&p(&[f(5), f(2), f(5)]));
        let b = canonical(&p(&[f(0), f(1), f(0)]));
        assert_eq!(a.0, b.0);
        assert_eq!(a.1, vec![5, 2]);
        assert_eq!(b.1, vec![0, 1]);
    }
}

mod lcut {
    use super::super::lcut::{goals, preconditions, Achievers, PartialAction, StartIndex};
    use super::super::lterm::{LAtom, LTerm, Scope};
    use super::super::objset::ObjSet;
    use super::super::plan::{Ctx, Plan};
    use super::super::task::LValue;
    use super::super::tests::load;
    use super::super::tests_tlmcut::{sample_plans, with_ctx, GRIPPER_DOMAIN, GRIPPER_PROBLEM};
    use crate::formula::Atom;
    use crate::terms::Term;

    fn obj(ctx: &Ctx, name: &str) -> crate::terms::Object {
        ctx.types
            .objects
            .find_object(Some(ctx.types.constants), name)
            .expect("object")
    }

    fn atom(ctx: &Ctx, domain: &crate::domain::Domain, predicate: &str, objects: &[&str]) -> LAtom {
        let predicate = domain
            .predicates
            .find_predicate(predicate)
            .expect("predicate");
        let terms = objects.iter().map(|n| Term::Object(obj(ctx, n))).collect();
        let fact = ctx.task.fact_of(&Atom { predicate, terms });
        let plan = Plan::initial(ctx).unwrap();
        Scope::new(ctx, &plan).lift(super::super::plan::GOAL_ID, &fact)
    }

    /// The achievers of `q` and the fresh domains they allocated.
    fn achievers_of(ctx: &Ctx, plan: &Plan, q: &LAtom) -> (Vec<PartialAction>, Vec<ObjSet>) {
        let live = vec![true; ctx.task.schemas.len()];
        let mut scope = Scope::new(ctx, plan);
        let mut out = Vec::new();
        Achievers::new(ctx.task).achievers(&mut scope, &live, q, &mut out);
        (out, scope.fresh)
    }

    fn name<'a>(ctx: &'a Ctx, pa: &PartialAction) -> &'a str {
        &ctx.task.schemas[pa.schema as usize].name
    }

    #[test]
    fn gripper_achievers_of_at() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = Plan::initial(ctx).unwrap();
            let q = atom(ctx, &domain, "at", &["ball1", "roomb"]);
            let (out, fresh) = achievers_of(ctx, &plan, &q);
            assert_eq!(out.len(), 1);
            assert_eq!(name(ctx, &out[0]), "drop");
            let args = &out[0].args;
            assert_eq!(args.len(), 3);
            assert_eq!(args[0], LTerm::Obj(obj(ctx, "ball1")));
            assert_eq!(args[1], LTerm::Obj(obj(ctx, "roomb")));
            let LTerm::Fresh(g) = args[2] else {
                panic!("gripper stays free: {:?}", args[2])
            };
            let dom = &fresh[g as usize];
            assert_eq!(dom.len(), 2);
            assert!(dom.contains(obj(ctx, "left")) && dom.contains(obj(ctx, "right")));
            let mut pre = Vec::new();
            let s2 = Scope {
                ctx,
                plan: &plan,
                fresh,
            };
            preconditions(&s2, &out[0], &mut pre);
            assert_eq!(pre.len(), 2);
        });
    }

    #[test]
    fn statics_filter_achievers() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = Plan::initial(ctx).unwrap();
            let q = atom(ctx, &domain, "at-robby", &["ball1"]);
            assert!(achievers_of(ctx, &plan, &q).0.is_empty());
            let q = atom(ctx, &domain, "at-robby", &["roomb"]);
            assert_eq!(achievers_of(ctx, &plan, &q).0.len(), 1);
        });
    }

    const PATH_DOMAIN: &str = "(define (domain path)
 (:predicates (edge ?a ?b) (at ?n))
 (:action move :parameters (?a ?b)
   :precondition (and (edge ?a ?b) (at ?a))
   :effect (and (at ?b) (not (at ?a)))))";

    const PATH_PROBLEM: &str = "(define (problem p) (:domain path)
 (:objects n0 n1 n2 n3 n4 n5 n6)
 (:init (edge n0 n1) (edge n1 n2) (edge n2 n3) (edge n3 n4) (edge n4 n5) (edge n5 n6) (at n0))
 (:goal (at n6)))";

    #[test]
    fn statics_narrow_fresh_domains() {
        let (domain, problem) = load(PATH_DOMAIN, PATH_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = Plan::initial(ctx).unwrap();
            let q = atom(ctx, &domain, "at", &["n6"]);
            let (out, _) = achievers_of(ctx, &plan, &q);
            assert_eq!(out.len(), 1);
            assert_eq!(
                out[0].args,
                vec![LTerm::Obj(obj(ctx, "n5")), LTerm::Obj(obj(ctx, "n6"))]
            );
            // Nothing leads into n0.
            let q = atom(ctx, &domain, "at", &["n0"]);
            assert!(achievers_of(ctx, &plan, &q).0.is_empty());
        });
    }

    #[test]
    fn start_atoms_include_committed_effects() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = sample_plans(ctx, 5000)
                .into_iter()
                .find(|p| (1..=p.num_steps()).any(|s| ctx.schema_of(p, s).name == "pick"))
                .expect("a plan with a pick");
            let step = (1..=plan.num_steps())
                .find(|&s| ctx.schema_of(&plan, s).name == "pick")
                .unwrap();
            let scope = Scope::new(ctx, &plan);
            let index = StartIndex::new(ctx);
            let mut starts = Vec::new();
            index.committed(&scope, &mut starts);
            let carry = ctx
                .schema_of(&plan, step)
                .assigns
                .iter()
                .find(|a| {
                    matches!(a.fact.value, LValue::Part { .. })
                        && a.fact.var
                            == ctx
                                .task
                                .fact_of(&Atom {
                                    predicate: domain.predicates.find_predicate("carry").unwrap(),
                                    terms: vec![
                                        Term::Object(obj(ctx, "ball1")),
                                        Term::Object(obj(ctx, "left")),
                                    ],
                                })
                                .var
                })
                .expect("carry assignment");
            assert!(starts.contains(&scope.lift(step, &carry.fact)));
            // Initial facts are reached.
            let q = atom(ctx, &domain, "at-robby", &["rooma"]);
            assert!(index.reached(&scope, &starts, &q));
            assert!(!index.reached(&scope, &starts, &atom(ctx, &domain, "at-robby", &["roomb"])));
            // Goals are the open conditions.
            let mut gs = Vec::new();
            goals(&scope, &mut gs);
            assert_eq!(gs.len(), plan.opens.iter().count());
        });
    }

    const TOKENS_DOMAIN: &str = "(define (domain tokens)
 (:predicates (token ?x) (job ?y) (have ?x) (done ?y))
 (:action use :parameters (?x ?y)
   :precondition (and (token ?x) (job ?y) (have ?x))
   :effect (and (not (have ?x)) (done ?y)))
 (:action make :parameters (?x)
   :precondition (and (token ?x))
   :effect (and (have ?x))))";

    const TOKENS_PROBLEM: &str = "(define (problem t2) (:domain tokens)
 (:objects t u a b)
 (:init (token t) (token u) (job a) (job b) (have t))
 (:goal (and (done a) (done b))))";

    #[test]
    fn none_conditions_admissible() {
        let (domain, problem) = load(TOKENS_DOMAIN, TOKENS_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let plan = Plan::initial(ctx).unwrap();
            let have = atom(ctx, &domain, "have", &["t"]);
            let none = LAtom {
                var: have.var,
                part: None,
                args: have.args.clone(),
            };
            let (out, _) = achievers_of(ctx, &plan, &none);
            assert_eq!(out.len(), 1);
            assert_eq!(name(ctx, &out[0]), "use");
            assert_eq!(out[0].args[0], LTerm::Obj(obj(ctx, "t")));
            let scope = Scope::new(ctx, &plan);
            let mut gs = Vec::new();
            goals(&scope, &mut gs);
            assert_eq!(gs.len(), 2);
            // `have(u)` has no initial value: its `none` is reached.
            let index = StartIndex::new(ctx);
            let mut starts = Vec::new();
            index.committed(&scope, &mut starts);
            let none_u = LAtom {
                var: have.var,
                part: None,
                args: vec![LTerm::Obj(obj(ctx, "u"))],
            };
            assert!(index.reached(&scope, &starts, &none_u));
            let none_t = LAtom {
                var: have.var,
                part: None,
                args: vec![LTerm::Obj(obj(ctx, "t"))],
            };
            assert!(!index.reached(&scope, &starts, &none_t));
            // A lifted `none` is reached when some instance may lack a value.
            let mut s2 = Scope::new(ctx, &plan);
            let any = s2.new_fresh([obj(ctx, "t"), obj(ctx, "u")].into_iter().collect());
            let none_any = LAtom {
                var: have.var,
                part: None,
                args: vec![any],
            };
            assert!(index.reached(&s2, &starts, &none_any));
            let only_t = s2.new_fresh([obj(ctx, "t")].into_iter().collect());
            let none_only_t = LAtom {
                var: have.var,
                part: None,
                args: vec![only_t],
            };
            assert!(!index.reached(&s2, &starts, &none_only_t));
        });
    }

    /// A ground `none` is reached exactly when the instance has no initial
    /// value or a committed step may write `none` to it.
    #[test]
    fn ground_none_reached_by_committed_writer() {
        let (domain, problem) = load(TOKENS_DOMAIN, TOKENS_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let have = atom(ctx, &domain, "have", &["t"]);
            let none_t = LAtom {
                var: have.var,
                part: None,
                args: have.args.clone(),
            };
            let index = StartIndex::new(ctx);
            let mut checked = 0;
            for plan in sample_plans(ctx, 300) {
                let scope = Scope::new(ctx, &plan);
                let mut starts = Vec::new();
                index.committed(&scope, &mut starts);
                let writes = (1..=plan.num_steps()).any(|s| {
                    ctx.schema_of(&plan, s).assigns.iter().any(|a| {
                        a.fact.value == LValue::None
                            && super::super::lterm::may_unify(
                                &scope,
                                &scope.lift(s, &a.fact),
                                &none_t,
                            )
                    })
                });
                assert_eq!(index.reached(&scope, &starts, &none_t), writes);
                checked += usize::from(writes);
            }
            assert!(checked > 0, "some sampled plan commits a `use` of t");
        });
    }
}

mod lmcut {
    use super::super::lcut::LCut;
    use super::super::plan::Plan;
    use super::super::relaxed::SCALE;
    use super::super::tests::load;
    use super::super::tests_tlmcut::{
        first_new_step, panel, solve_lane, with_ctx, GRIPPER_DOMAIN, GRIPPER_PROBLEM, ONE_BALL,
        UNREACHABLE,
    };
    use super::super::tlmcut::unscale;

    /// The paper's line-14 cut reduction (drop on unifiability) gives 5 here;
    /// the optimum is `M, A` at cost 2.
    pub(crate) const UNIFY_DOMAIN: &str = "(define (domain unify)
 (:requirements :strips :action-costs)
 (:constants o1 o2)
 (:predicates (s) (g) (p ?x))
 (:functions (total-cost) - number)
 (:action Z :parameters () :precondition (p o1) :effect (and (g)))
 (:action A :parameters (?x) :precondition (p ?x) :effect (and (g) (increase (total-cost) 1)))
 (:action M :parameters () :precondition (s) :effect (and (p o2) (increase (total-cost) 1)))
 (:action N :parameters () :precondition (s) :effect (and (p o1) (increase (total-cost) 5))))";

    pub(crate) const UNIFY_PROBLEM: &str = "(define (problem u) (:domain unify)
 (:init (s) (= (total-cost) 0))
 (:goal (g))
 (:metric minimize (total-cost)))";

    pub(crate) const PATH_DOMAIN: &str = "(define (domain path)
 (:predicates (connected ?a ?b) (at ?n))
 (:action move :parameters (?a ?b)
   :precondition (and (connected ?a ?b) (at ?a))
   :effect (and (at ?b) (not (at ?a)))))";

    pub(crate) const PATH_PROBLEM: &str = "(define (problem p) (:domain path)
 (:objects n0 n1 n2 n3 n4 n5 n6)
 (:init (connected n0 n1) (connected n1 n2) (connected n2 n3) (connected n3 n4)
   (connected n4 n5) (connected n5 n6) (at n0))
 (:goal (at n6)))";

    fn root_value(domain: &str, problem: &str) -> Option<u64> {
        let (domain, problem) = load(domain, problem);
        with_ctx(&domain, &problem, |ctx| {
            let lcut = LCut::new(ctx).expect("builds");
            let root = Plan::initial(ctx).unwrap();
            lcut.evaluate(ctx, &root, None).map(|r| r.value)
        })
    }

    #[test]
    fn subsumption_rule_is_admissible() {
        assert_eq!(
            root_value(UNIFY_DOMAIN, UNIFY_PROBLEM),
            Some(2 * u64::from(SCALE))
        );
    }

    #[test]
    fn lifted_lmcut_root_gripper() {
        let v = root_value(GRIPPER_DOMAIN, GRIPPER_PROBLEM).expect("alive");
        eprintln!("gripper root: {v} ({} after unscale)", unscale(v));
        assert!(v > 0 && v <= 5 * u64::from(SCALE), "{v}");
    }

    #[test]
    fn lifted_lmcut_root_admissible() {
        let mut tasks = panel();
        tasks.push(load(UNIFY_DOMAIN, UNIFY_PROBLEM));
        tasks.push(load(PATH_DOMAIN, PATH_PROBLEM));
        for (domain, problem) in tasks {
            let value = with_ctx(&domain, &problem, |ctx| {
                let lcut = LCut::new(ctx).expect("builds");
                let root = Plan::initial(ctx).unwrap();
                lcut.evaluate(ctx, &root, None).expect("alive").value
            });
            let optimum = solve_lane(&domain, &problem, "ZLIFO@BLIND").cost;
            eprintln!(
                "{}: root {value} ({}), optimum {optimum}",
                domain.name,
                unscale(value)
            );
            assert!(
                unscale(value) <= optimum as f32,
                "{}: {value} > {optimum}",
                domain.name
            );
        }
    }

    #[test]
    fn lifted_committed_effects_are_free() {
        let (domain, problem) = load(GRIPPER_DOMAIN, ONE_BALL);
        with_ctx(&domain, &problem, |ctx| {
            let lcut = LCut::new(ctx).expect("builds");
            let root = Plan::initial(ctx).unwrap();
            // pick, move, drop.
            assert_eq!(
                lcut.evaluate(ctx, &root, None).unwrap().value,
                3 * u64::from(SCALE)
            );
            // With `drop` committed, only pick and move remain.
            assert_eq!(
                lcut.evaluate(ctx, &first_new_step(ctx), None)
                    .unwrap()
                    .value,
                2 * u64::from(SCALE)
            );
        });
    }

    #[test]
    fn lifted_dead_when_open_unreachable() {
        assert_eq!(root_value(GRIPPER_DOMAIN, UNREACHABLE), None);
    }

    #[test]
    fn recursive_domain_terminates() {
        assert_eq!(
            root_value(PATH_DOMAIN, PATH_PROBLEM),
            Some(6 * u64::from(SCALE))
        );
    }

    #[test]
    fn cuts_sum_to_the_value_and_respect_initial_costs() {
        let (domain, problem) = load(UNIFY_DOMAIN, UNIFY_PROBLEM);
        with_ctx(&domain, &problem, |ctx| {
            let lcut = LCut::new(ctx).expect("builds");
            let root = Plan::initial(ctx).unwrap();
            let r = lcut.evaluate(ctx, &root, None).unwrap();
            assert_eq!(
                r.cuts.iter().map(|(_, k)| u64::from(*k)).sum::<u64>(),
                r.value
            );
            assert!(r
                .cuts
                .iter()
                .all(|(members, k)| !members.is_empty() && *k > 0));
            // Halved costs halve the value.
            let half: Vec<u32> = lcut.schema_costs().iter().map(|c| c / 2).collect();
            assert_eq!(
                lcut.evaluate(ctx, &root, Some(&half)).unwrap().value,
                u64::from(SCALE)
            );
        });
    }

    /// `cost + LCut` never exceeds the cheapest completion found by
    /// uniform-cost search, on plans on and off optimal paths, and a plan
    /// with a completion is never declared dead.
    #[test]
    fn lifted_lmcut_admissible_on_sampled_plans() {
        use super::super::tests_tlmcut::{audit_panel, optimum_below, sample_plans, walk_plans};
        let mut checked = 0;
        let mut tasks = panel();
        tasks.extend(audit_panel());
        tasks.push(load(UNIFY_DOMAIN, UNIFY_PROBLEM));
        tasks.push(load(PATH_DOMAIN, PATH_PROBLEM));
        for (domain, problem) in tasks {
            with_ctx(&domain, &problem, |ctx| {
                let lcut = LCut::new(ctx).expect("builds");
                let tokens = super::super::token::Tokens::new(ctx.task);
                let mut plans = sample_plans(ctx, 300);
                plans.extend(walk_plans(ctx, 200, 12, 17));
                for plan in plans {
                    let Some(optimum) = optimum_below(ctx, &domain, &problem, &plan, 20_000) else {
                        continue;
                    };
                    let value = lcut
                        .evaluate(ctx, &plan, None)
                        .expect("a plan with a completion is not dead")
                        .value;
                    assert!(
                        plan.cost as u64 * u64::from(SCALE) + value
                            <= optimum as u64 * u64::from(SCALE),
                        "{}: cost {} + LCut {} exceeds optimum {optimum}",
                        domain.name,
                        plan.cost,
                        value as f64 / f64::from(SCALE)
                    );
                    // TLLMCUT (unscaled, finite when a completion exists).
                    let t = super::super::lcut::tllmcut(&lcut, &tokens, ctx, &plan);
                    assert!(
                        t.is_finite(),
                        "{}: TLLMCUT dead on a plan with a completion",
                        domain.name
                    );
                    assert!(
                        plan.cost as f64 + f64::from(t) <= optimum as f64 + 1e-3,
                        "{}: cost {} + TLLMCUT {t} exceeds optimum {optimum}",
                        domain.name,
                        plan.cost
                    );
                    // LHMAX (scaled like LCut).
                    let h = super::super::lhmax::node_hmax(&lcut, ctx, &plan)
                        .expect("a plan with a completion is not dead under h^max");
                    assert!(
                        plan.cost as u64 * u64::from(SCALE) + h
                            <= optimum as u64 * u64::from(SCALE),
                        "{}: cost {} + LHMAX {} exceeds optimum {optimum}",
                        domain.name,
                        plan.cost,
                        h as f64 / f64::from(SCALE)
                    );
                    checked += 1;
                }
            });
        }
        eprintln!("checked {checked} plans");
        assert!(checked > 1000);
    }
}

mod lanes {
    use super::super::dead::Mode;
    use super::super::heuristic::Kind;
    use super::super::search::Audit;
    use super::super::tests::load;
    use super::super::tests_tlmcut::{
        audit_panel, estimator, panel, run, sample_plans, solve_lane, with_ctx, GRIPPER_DOMAIN,
        GRIPPER_PROBLEM, TOKENS_DOMAIN, TOKENS_PROBLEM,
    };
    use super::lmcut::{UNIFY_DOMAIN, UNIFY_PROBLEM};

    const LIFTED_LANES: [&str; 3] = ["ZLIFO@LLMCUT", "DEND-LC@TLLMCUT", "ZLIFO@LHMAX"];

    /// Options that need the ground relaxed task, with a value that turns
    /// each on.
    const GROUND_OPTIONS: [(&str, &str); 7] = [
        ("POTOROO_LFDR_SEQ", "1"),
        ("POTOROO_LFDR_DEADH2", "pop"),
        ("POTOROO_LFDR_CAUSAL", "1"),
        ("POTOROO_LFDR_CORE", "1"),
        ("POTOROO_LFDR_LMCUT_FD", "1"),
        ("POTOROO_LFDR_ALT", "1"),
        ("POTOROO_LFDR_COVER", "1"),
    ];

    /// The recorded best lifted configuration's options, less `SEQ`.
    const BEST_ENV: [(&str, &str); 4] = [
        ("POTOROO_LFDR_POSITIVE", "1"),
        ("POTOROO_LFDR_ZEROMODE", "lifted"),
        ("POTOROO_LFDR_ZERO", "1000"),
        ("POTOROO_LFDR_ZERO_FF", "1"),
    ];

    /// Runs the ignored test `name` of this module in a child process with
    /// `env` set: the options are read once per process, so setting them
    /// here would leak into tests running alongside.
    fn in_child(name: &str, env: &[(&str, &str)]) {
        let path = format!("lifted_fdr::tests_lifted_cut::lanes::{name}");
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command.args([
            path.as_str(),
            "--exact",
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ]);
        for (k, v) in env {
            command.env(k, v);
        }
        let out = command.output().expect("runs the test binary");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains("1 passed"),
            "{name} with {env:?} failed:\n{stdout}\n{stderr}"
        );
    }

    fn builds() -> (usize, usize) {
        (
            super::super::relaxed::BUILDS.with(|c| c.get()),
            crate::planning_graph::BUILDS.with(|c| c.get()),
        )
    }

    #[test]
    fn lifted_lanes_solve_optimally() {
        for (d, p) in [
            (GRIPPER_DOMAIN, GRIPPER_PROBLEM),
            (TOKENS_DOMAIN, TOKENS_PROBLEM),
            (UNIFY_DOMAIN, UNIFY_PROBLEM),
        ] {
            let (domain, problem) = load(d, p);
            let blind = solve_lane(&domain, &problem, "ZLIFO@BLIND").cost;
            for lane in LIFTED_LANES {
                assert_eq!(
                    solve_lane(&domain, &problem, lane).cost,
                    blind,
                    "{}: {lane}",
                    domain.name
                );
            }
        }
    }

    fn never_ground() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        // The counters count: a ground cut lane builds both.
        let before = builds();
        solve_lane(&domain, &problem, "ZLIFO@TLMCUT");
        let after = builds();
        assert!(
            after.0 > before.0 && after.1 > before.1,
            "{before:?} -> {after:?}"
        );
        for lane in LIFTED_LANES.into_iter().chain(["MW-Loc@TLLMCUT"]) {
            let before = builds();
            solve_lane(&domain, &problem, lane);
            assert_eq!(
                builds(),
                before,
                "{lane} built the relaxed task or the planning graph"
            );
        }
    }

    #[test]
    fn lifted_lanes_never_ground() {
        never_ground();
        in_child("never_ground_child", &BEST_ENV);
    }

    #[test]
    #[ignore = "run by lifted_lanes_never_ground with the best configuration's options"]
    fn never_ground_child() {
        never_ground();
    }

    #[test]
    fn lifted_lanes_reject_ground_options() {
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        for lane in LIFTED_LANES {
            let config = super::super::Config {
                lanes: vec![super::super::Lane::parse(lane).unwrap()],
                dead_h2: Some(Mode::Pop),
                ..super::super::Config::default()
            };
            let error = super::super::solve(&domain, &problem, &config)
                .err()
                .expect("rejected");
            assert!(error.0.contains("POTOROO_LFDR_DEADH2"), "{lane}: {error}");
        }
        for (option, value) in GROUND_OPTIONS {
            in_child("reject_child", &[(option, value), ("CHILD_OPTION", option)]);
        }
    }

    #[test]
    #[ignore = "run by lifted_lanes_reject_ground_options with one option set"]
    fn reject_child() {
        let option = std::env::var("CHILD_OPTION").unwrap();
        let (domain, problem) = load(GRIPPER_DOMAIN, GRIPPER_PROBLEM);
        for lane in LIFTED_LANES {
            let config = super::super::Config {
                lanes: vec![super::super::Lane::parse(lane).unwrap()],
                ..super::super::Config::default()
            };
            let error = super::super::solve(&domain, &problem, &config)
                .err()
                .expect("rejected");
            assert!(
                error.0.contains(&option) && error.0.contains(lane),
                "{lane}: {error}"
            );
        }
        // A ground lane still takes the option.
        let config = super::super::Config {
            lanes: vec![super::super::Lane::parse("ZLIFO@TLMCUT").unwrap()],
            ..super::super::Config::default()
        };
        assert!(super::super::solve(&domain, &problem, &config).is_ok());
    }

    #[test]
    fn lifted_audit_passes_on_panel() {
        for (domain, problem) in audit_panel() {
            for lane in [
                "ZLIFO@LLMCUT",
                "DEND-LC@TLLMCUT",
                "MW-Loc@TLLMCUT",
                "ZLIFO@LHMAX",
            ] {
                assert!(matches!(
                    run(&domain, &problem, &[lane], 1.0, Audit::Lane).0,
                    super::super::Outcome::Solved(_)
                ));
            }
            for shadow in [Kind::LLmCut, Kind::Tllmcut, Kind::LHmax] {
                for lane in ["ZLIFO@ADD", "MW-Loc@TADD", "ZLIFO@OC"] {
                    assert!(matches!(
                        run(&domain, &problem, &[lane], 1.0, Audit::Shadow(shadow)).0,
                        super::super::Outcome::Solved(_)
                    ));
                }
            }
        }
    }

    #[test]
    fn tllmcut_at_least_llmcut() {
        let mut stronger = 0;
        let mut compared = 0;
        for (domain, problem) in panel() {
            with_ctx(&domain, &problem, |ctx| {
                let low = estimator(ctx, &domain, &problem, Kind::LLmCut);
                let high = estimator(ctx, &domain, &problem, Kind::Tllmcut);
                for plan in sample_plans(ctx, 2000) {
                    let (l, h) = (low.estimate(ctx, &plan), high.estimate(ctx, &plan));
                    assert!(h >= l, "TLLMCUT {h} < LLMCUT {l}");
                    compared += 1;
                    if h > l {
                        stronger += 1;
                    }
                }
            });
        }
        assert!(compared > 1000);
        assert!(stronger > 0);
        eprintln!("TLLMCUT > LLMCUT on {stronger} of {compared} sampled plans");
    }
}

mod lhmax {
    use super::super::lcut::LCut;
    use super::super::lhmax::node_hmax;
    use super::super::plan::Plan;
    use super::super::relaxed::SCALE;
    use super::super::tests::load;
    use super::super::tests_tlmcut::{
        first_new_step, with_ctx, GRIPPER_DOMAIN, GRIPPER_PROBLEM, ONE_BALL, UNREACHABLE,
    };

    fn root(domain: &str, problem: &str) -> Option<u64> {
        let (domain, problem) = load(domain, problem);
        with_ctx(&domain, &problem, |ctx| {
            let lcut = LCut::new(ctx).expect("builds");
            node_hmax(&lcut, ctx, &Plan::initial(ctx).unwrap())
        })
    }

    #[test]
    fn lhmax_root_gripper() {
        assert_eq!(
            root(GRIPPER_DOMAIN, GRIPPER_PROBLEM),
            Some(2 * u64::from(SCALE))
        );
    }

    #[test]
    fn lhmax_committed_effects_are_free() {
        let (domain, problem) = load(GRIPPER_DOMAIN, ONE_BALL);
        with_ctx(&domain, &problem, |ctx| {
            let lcut = LCut::new(ctx).expect("builds");
            let at_root = node_hmax(&lcut, ctx, &Plan::initial(ctx).unwrap()).unwrap();
            let with_drop = node_hmax(&lcut, ctx, &first_new_step(ctx)).unwrap();
            assert_eq!(at_root, 2 * u64::from(SCALE));
            assert!(with_drop < at_root, "{with_drop} >= {at_root}");
        });
    }

    #[test]
    fn lhmax_dead_when_open_unreachable() {
        assert_eq!(root(GRIPPER_DOMAIN, UNREACHABLE), None);
    }

    /// The TOKENS task and the audit panel are covered by
    /// `lifted_lanes_solve_optimally` and `lifted_audit_passes_on_panel`,
    /// which include the LHMAX lane and shadow.
    #[test]
    fn lhmax_lane_solves_optimally() {
        use super::super::tests_tlmcut::solve_lane;
        for (d, p) in [
            (GRIPPER_DOMAIN, GRIPPER_PROBLEM),
            (super::lmcut::UNIFY_DOMAIN, super::lmcut::UNIFY_PROBLEM),
        ] {
            let (domain, problem) = load(d, p);
            let blind = solve_lane(&domain, &problem, "ZLIFO@BLIND").cost;
            assert_eq!(
                solve_lane(&domain, &problem, "ZLIFO@LHMAX").cost,
                blind,
                "{}",
                domain.name
            );
        }
    }
}
