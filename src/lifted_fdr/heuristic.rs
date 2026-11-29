//! Plan ranking for lifted FDR search.
//!
//! ADD sums, over open conditions, the additive cost of the cheapest reachable
//! ground atom the condition's pattern admits under the plan's bindings
//! (the lifted planner's relaxed planning graph). A part value is its atom; a
//! `none` value (only negated binary atoms in the supported fragment) is the
//! atom's negation. A condition an existing step or the initial state may
//! supply consistently costs nothing under ADDR (reuse, as in the ground FDR
//! ADDR).

use std::rc::Rc;

use crate::domain::Domain;
use crate::params::Parameters;
use crate::planning_graph::{HeuristicValue, PlanningGraph};
use crate::problem::Problem;
use crate::search::SearchContext;

use crate::formula::Atom;
use crate::planning_graph::hv_min;
use crate::terms::{Object, Term};

use super::binds::{ClassId, Resolved};
use super::plan::{reusable, Ctx, Plan};
use super::task::LValue;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Number of open conditions.
    Oc,
    /// ADD over the graph's pattern minimum, ignoring narrowed domains
    /// (VHPOP's lifted ADD).
    Padd,
    /// Additive cost of open conditions (VHPOP ADD; no reuse, as FDR `ADD`).
    Add,
    /// ADD where a condition an existing step already supplies costs nothing.
    Addr,
    /// ADD plus value-token deficits (the ground planner's `TADD`).
    Tadd,
    /// `TADD` with `ADDR`'s direct reuse: an open condition an existing step
    /// that may precede its consumer supplies consistently costs nothing and
    /// is not charged as a new producer in the token matching.
    Taddr,
    /// Zero: uniform-cost search. Admissible.
    Blind,
    /// LM-cut on the node relaxation ([`super::tlmcut`]). Admissible.
    LmCut,
    /// LM-cut plus value-token landmarks, cost-partitioned
    /// ([`super::tlmcut`]). Admissible, and never below `LmCut`.
    Tlmcut,
    /// The LP optimum over `Tlmcut`'s landmarks ([`super::oclp`]).
    /// Admissible, never below `Tlmcut`, and slow: a test oracle.
    Oclp,
    /// `Oclp` plus net-change constraints in which each committed step
    /// occurs once ([`super::oclp::ocseq`]). Admissible, never below
    /// `Tlmcut`.
    Ocseq,
    /// Lifted LM-cut ([`super::lcut`]): no ground task, no planning graph.
    /// Admissible.
    LLmCut,
    /// `LLmCut` plus value-token landmarks, cost-partitioned as `Tlmcut`
    /// ([`super::lcut::tllmcut`]). Admissible, and never below `LLmCut`.
    Tllmcut,
    /// Per-node lifted h^max ([`super::lhmax`]): no ground task, no planning
    /// graph. Admissible.
    LHmax,
}

/// Largest product of narrowed domains enumerated per condition.
const ENUMERATION_LIMIT: usize = 512;

impl Kind {
    pub fn parse(name: &str) -> Result<Kind, String> {
        match name.to_ascii_uppercase().as_str() {
            "OC" => Ok(Kind::Oc),
            "ADD" => Ok(Kind::Add),
            "PADD" => Ok(Kind::Padd),
            "ADDR" => Ok(Kind::Addr),
            "TADD" => Ok(Kind::Tadd),
            "TADDR" => Ok(Kind::Taddr),
            "BLIND" => Ok(Kind::Blind),
            "LMCUT" => Ok(Kind::LmCut),
            "TLMCUT" => Ok(Kind::Tlmcut),
            "OCLP" => Ok(Kind::Oclp),
            "OCSEQ" => Ok(Kind::Ocseq),
            "LLMCUT" => Ok(Kind::LLmCut),
            "TLLMCUT" => Ok(Kind::Tllmcut),
            "LHMAX" => Ok(Kind::LHmax),
            _ => Err(format!(
                "unknown lifted FDR heuristic `{name}` (OC, ADD, PADD, ADDR, TADD, TADDR, BLIND, LMCUT, TLMCUT, OCLP, OCSEQ, LLMCUT, TLLMCUT, LHMAX)"
            )),
        }
    }

    /// Whether the ranking never exceeds the cost of the steps a solution
    /// adds to the plan.
    pub fn admissible(self) -> bool {
        matches!(
            self,
            Kind::Blind
                | Kind::LmCut
                | Kind::Tlmcut
                | Kind::Oclp
                | Kind::Ocseq
                | Kind::LLmCut
                | Kind::Tllmcut
                | Kind::LHmax
        )
    }

    /// Whether the ranking is computed on the lifted task alone: it builds
    /// neither the ground relaxed task nor the planning graph.
    pub fn lifted(self) -> bool {
        matches!(self, Kind::LLmCut | Kind::Tllmcut | Kind::LHmax)
    }

    /// Whether the ranking needs the ground relaxed task.
    pub(crate) fn needs_cuts(self) -> bool {
        matches!(self, Kind::LmCut | Kind::Tlmcut | Kind::Oclp | Kind::Ocseq)
    }
}

/// `OCSEQ` ranks generated plans by `TLMCUT` and solves its LP only when a
/// plan is popped ([`Estimator::exact`]); `POTOROO_LFDR_LAZY=0` solves it on
/// generation.
pub(crate) fn lazy_ocseq() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("POTOROO_LFDR_LAZY").map_or(true, |v| v != "0"))
}

pub struct Estimator {
    kind: Kind,
    /// Evaluate conditions over propagated binding domains (not for PADD).
    use_domains: bool,
    /// Patterns are passed to the graph with bound terms substituted, so its
    /// binding-aware matching needs no constraints.
    empty: Rc<crate::bindings::Bindings>,
    graph: Option<Rc<PlanningGraph>>,
    /// A reusable atom buffer for evaluating conditions.
    scratch: std::cell::Cell<Atom>,
    /// Token tables for `TADD`, built on first use.
    tokens: std::cell::OnceCell<super::token::Tokens>,
    /// The ground relaxed task of the cut-based rankings ([`Estimator::prepare`]).
    cuts: Option<Rc<super::tlmcut::Cuts>>,
    /// The lifted LM-cut of the lifted rankings ([`Estimator::prepare`]).
    lcut: Option<Rc<super::lcut::LCut>>,
}

impl Estimator {
    /// An estimator sharing the planning graph in `graph`, building it on
    /// first need. Lifted rankings ([`Kind::lifted`]) never build it.
    pub fn new_shared(
        domain: &Domain,
        problem: &Problem,
        kind: Kind,
        graph: &mut Option<Rc<PlanningGraph>>,
    ) -> Self {
        let needed = kind != Kind::Oc && !kind.lifted();
        if needed && graph.is_none() {
            let params = Parameters::default();
            let search = SearchContext::new(domain, problem, &params);
            *graph = Some(search.planning_graph());
        }
        Estimator {
            kind,
            graph: if needed { graph.clone() } else { None },
            use_domains: matches!(kind, Kind::Add | Kind::Addr | Kind::Tadd | Kind::Taddr),
            empty: crate::bindings::Bindings::empty(),
            scratch: std::cell::Cell::new(Atom {
                predicate: crate::predicates::Predicate(0),
                terms: Vec::new(),
            }),
            tokens: std::cell::OnceCell::new(),
            cuts: None,
            lcut: None,
        }
    }

    /// Builds what a cut-based ranking needs, sharing it through `cuts`
    /// (ground) or `lcut` (lifted). Must be called before
    /// [`Estimator::estimate`] for those rankings, and before
    /// [`Estimator::open_value`] for the lifted ones.
    pub fn prepare(
        &mut self,
        ctx: &Ctx,
        cuts: &mut Option<Rc<super::tlmcut::Cuts>>,
        lcut: &mut Option<Rc<super::lcut::LCut>>,
    ) -> Result<(), super::relaxed::BuildError> {
        if self.kind.lifted() {
            if lcut.is_none() {
                *lcut = Some(Rc::new(super::lcut::LCut::new(ctx)?));
            }
            self.lcut = lcut.clone();
            return Ok(());
        }
        if !self.kind.needs_cuts() {
            return Ok(());
        }
        if cuts.is_none() {
            *cuts = Some(Rc::new(super::tlmcut::Cuts::new(ctx)?));
        }
        self.cuts = cuts.clone();
        Ok(())
    }

    /// The planning-graph value of one open condition (infinite when no graph
    /// is built).
    pub fn open_value(&self, ctx: &Ctx, plan: &Plan, open: super::plan::Open) -> HeuristicValue {
        self.open_value_in(ctx, plan, open, false)
    }

    /// The planning-graph value of one open condition: the cheapest ground
    /// atom it admits. Bound terms are substituted; terms of one class share
    /// a variable. With `use_domains`, classes whose maintained domain is
    /// narrower than their type range over those objects only, enumerated
    /// when the product is small; other variables keep the graph's pattern
    /// minimum over type-compatible objects.
    ///
    /// A lifted ranking has no graph: the value is the least h^add over the
    /// reachable ground atoms the condition admits under the plan's bindings
    /// (class domains always respected), from the lifted LM-cut's static atom
    /// table ([`super::atoms::AtomTable::min_over`]), unscaled. Its work
    /// field is that cost rounded up (the graph's work counts the actions of
    /// the additive estimate, which this equals under unit costs) and its
    /// makespan the same cost; infinite when it admits no reachable atom.
    pub fn open_value_in(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        open: super::plan::Open,
        use_domains: bool,
    ) -> HeuristicValue {
        if self.kind.lifted() {
            let lcut = self.lcut.as_ref().expect("Estimator::prepare was called");
            let fact = ctx.condition(plan, open.consumer(), open.cond);
            return match lcut
                .table()
                .min_over(ctx, plan, open.consumer(), fact, true)
            {
                None => HeuristicValue::INFINITE,
                Some(v) => {
                    let cost = v as f32 / super::relaxed::SCALE as f32;
                    let work = i32::try_from(v.div_ceil(super::relaxed::SCALE)).unwrap_or(i32::MAX);
                    HeuristicValue::new(cost, work, cost)
                }
            };
        }
        let Some(graph) = self.graph.as_ref() else {
            return HeuristicValue::ZERO;
        };
        let fact = ctx.condition(plan, open.consumer(), open.cond);
        let negated = fact.value == LValue::None;
        // Reuse one atom buffer across evaluations.
        let mut atom = self.scratch.replace(Atom {
            predicate: crate::predicates::Predicate(0),
            terms: Vec::new(),
        });
        atom.predicate = ctx.task.atom_terms_into(fact, &mut atom.terms);
        let value = self.atom_value(ctx, plan, open, use_domains, graph, negated, &mut atom);
        self.scratch.set(atom);
        value
    }

    #[allow(clippy::too_many_arguments)]
    fn atom_value(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        open: super::plan::Open,
        use_domains: bool,
        graph: &PlanningGraph,
        negated: bool,
        atom: &mut Atom,
    ) -> HeuristicValue {
        let b = &plan.bindings;
        // Positions per unbound class, and the class's representative term.
        let mut classes: Vec<(ClassId, Vec<usize>, Term)> = Vec::new();
        for (i, t) in atom.terms.iter_mut().enumerate() {
            match b.resolve(*t, open.consumer()) {
                Resolved::Object(o) => *t = Term::Object(o),
                Resolved::Class(k) => match classes.iter_mut().find(|(c, _, _)| *c == k) {
                    Some((_, positions, first)) => {
                        positions.push(i);
                        *t = *first;
                    }
                    None => classes.push((k, vec![i], *t)),
                },
            }
        }
        let empty = &self.empty;
        let value_of = |atom: &Atom| {
            if negated {
                graph.heuristic_value_negation(atom, open.consumer(), Some((&ctx.types, empty)))
            } else {
                graph.heuristic_value_atom(atom, open.consumer(), Some((&ctx.types, empty)))
            }
        };
        if !use_domains {
            return value_of(atom);
        }
        let narrowed: Vec<(Vec<usize>, Vec<Object>)> = classes
            .iter()
            .filter_map(|(k, positions, first)| {
                let Term::Variable(v) = first else {
                    return None;
                };
                let domain = b.domain(*k);
                (domain.len() < ctx.type_set(*v).len())
                    .then(|| (positions.clone(), domain.iter().collect()))
            })
            .collect();
        let product = narrowed
            .iter()
            .try_fold(1usize, |acc, (_, d)| acc.checked_mul(d.len()));
        if narrowed.is_empty() || product.is_none_or(|p| p > ENUMERATION_LIMIT) {
            return value_of(atom);
        }
        if product == Some(0) {
            return HeuristicValue::INFINITE;
        }
        let mut best = HeuristicValue::INFINITE;
        let mut index = vec![0usize; narrowed.len()];
        let mut probe = atom.clone();
        loop {
            for (k, (positions, objects)) in narrowed.iter().enumerate() {
                for &p in positions {
                    probe.terms[p] = Term::Object(objects[index[k]]);
                }
            }
            best = hv_min(best, value_of(&probe));
            if best.zero() {
                return best;
            }
            let mut k = 0;
            loop {
                if k == narrowed.len() {
                    return best;
                }
                index[k] += 1;
                if index[k] < narrowed[k].1.len() {
                    break;
                }
                index[k] = 0;
                k += 1;
            }
        }
    }

    /// Called before a plan's children are ranked.
    pub fn begin_expansion(&self, ctx: &Ctx, plan: &Plan) {
        if let Some(cuts) = &self.cuts {
            cuts.begin_expansion(ctx, plan);
        }
    }

    /// The full ranking of a plan that [`Estimator::estimate`] ranked
    /// cheaply (lazy `OCSEQ`), or `None` when the estimate was already full.
    pub fn exact(&self, ctx: &Ctx, plan: &Plan) -> Option<f32> {
        (self.kind == Kind::Ocseq && lazy_ocseq()).then(|| {
            super::tlmcut::ocseq(
                self.cuts.as_ref().expect("Estimator::prepare was called"),
                self.tokens
                    .get_or_init(|| super::token::Tokens::new(ctx.task)),
                ctx,
                plan,
            )
        })
    }

    pub fn estimate(&self, ctx: &Ctx, plan: &Plan) -> f32 {
        match self.kind {
            Kind::Oc => plan.num_opens as f32,
            Kind::Blind => 0.0,
            Kind::LmCut => self
                .cuts
                .as_ref()
                .expect("Estimator::prepare was called")
                .lmcut(ctx, plan),
            Kind::Oclp => super::tlmcut::oclp(
                self.cuts.as_ref().expect("Estimator::prepare was called"),
                self.tokens
                    .get_or_init(|| super::token::Tokens::new(ctx.task)),
                ctx,
                plan,
            ),
            Kind::Ocseq if lazy_ocseq() => super::tlmcut::tlmcut(
                self.cuts.as_ref().expect("Estimator::prepare was called"),
                self.tokens
                    .get_or_init(|| super::token::Tokens::new(ctx.task)),
                ctx,
                plan,
            ),
            Kind::Ocseq => super::tlmcut::ocseq(
                self.cuts.as_ref().expect("Estimator::prepare was called"),
                self.tokens
                    .get_or_init(|| super::token::Tokens::new(ctx.task)),
                ctx,
                plan,
            ),
            Kind::LLmCut => match self
                .lcut
                .as_ref()
                .expect("Estimator::prepare was called")
                .evaluate(ctx, plan, None)
            {
                Some(result) => super::tlmcut::unscale(result.value),
                None => f32::INFINITY,
            },
            Kind::LHmax => match super::lhmax::node_hmax(
                self.lcut.as_ref().expect("Estimator::prepare was called"),
                ctx,
                plan,
            ) {
                Some(value) => super::tlmcut::unscale(value),
                None => f32::INFINITY,
            },
            Kind::Tllmcut => super::lcut::tllmcut(
                self.lcut.as_ref().expect("Estimator::prepare was called"),
                self.tokens
                    .get_or_init(|| super::token::Tokens::new(ctx.task)),
                ctx,
                plan,
            ),
            Kind::Tlmcut => super::tlmcut::tlmcut(
                self.cuts.as_ref().expect("Estimator::prepare was called"),
                self.tokens
                    .get_or_init(|| super::token::Tokens::new(ctx.task)),
                ctx,
                plan,
            ),
            Kind::Add | Kind::Padd | Kind::Addr | Kind::Tadd | Kind::Taddr => {
                let reuse = matches!(self.kind, Kind::Addr | Kind::Taddr);
                let tokens = matches!(self.kind, Kind::Tadd | Kind::Taddr);
                let mut charged: Vec<(usize, u16)> = Vec::new();
                let mut total = 0.0;
                for open in plan.opens.iter() {
                    let value = self.open_value_in(ctx, plan, *open, self.use_domains);
                    let cost = value.add_cost();
                    if cost == 0.0 {
                        continue;
                    }
                    let reused = reuse && reusable(ctx, plan, *open);
                    if tokens && !reused {
                        charged.push((open.consumer(), open.cond));
                    }
                    if !cost.is_finite() || cost >= i32::MAX as f32 {
                        if reused {
                            continue;
                        }
                        return f32::INFINITY;
                    }
                    if reused {
                        continue;
                    }
                    total += cost;
                }
                if tokens {
                    total += self
                        .tokens
                        .get_or_init(|| super::token::Tokens::new(ctx.task))
                        .deficit(ctx, plan, &charged);
                }
                total
            }
        }
    }
}
