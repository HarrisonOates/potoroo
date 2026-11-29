//! Best-first search over lifted FDR partial plans, completion grounding, and
//! an independent STRIPS check of every returned plan.

use std::collections::{BinaryHeap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use crate::bindings::TypeContext;
use crate::chain;
use crate::domain::Domain;
use crate::formula::{Atom, Formula, Literal};
use crate::orderings::StepTime;
use crate::problem::Problem;
use crate::terms::{Object, Term};

use super::heuristic::Estimator;
use super::plan::{refine_open, refine_threat, Ctx, GlobalTypes, Plan};
use super::task::{LiftedTask, Unsupported};

/// The lanes run when none are given: ZLIFO and MW-Loc ranked by lifted
/// TADD, the second with degree binding. On the 10 s panel screen each TADD
/// lane beats its ADD counterpart alone, and the pair (125/420) beats five
/// ADD/PADD lanes (113) and a third TADD lane (119): every lane divides the
/// budget (`investigation/lifted-fdr/findings.md`).
pub const DEFAULT_LANES: [&str; 2] = ["ZLIFO@TADD", "MW-Loc@TADD+deg"];

/// One independent best-first search: a flaw order and a ranking heuristic.
#[derive(Debug, Clone)]
pub struct Lane {
    pub name: String,
    pub flaw_order: crate::heuristics::FlawSelectionOrder,
    pub heuristic: super::heuristic::Kind,
    /// Bind any class whose surviving domain is no larger than the number of
    /// separable threats it touches (`+deg`).
    pub degree_binding: bool,
    /// This lane's heuristic weight (`*W` suffix), in place of
    /// [`Config::weight`].
    pub weight: Option<f32>,
    /// Path-max for this lane (`+pm` on, `-pm` off), in place of
    /// `POTOROO_LFDR_PATHMAX`.
    pub pathmax: Option<bool>,
}

impl Lane {
    /// Parses `ORDER[@HEUR][+deg][+pm|-pm][*W]`; the heuristic defaults to `ADD`.
    pub fn parse(spec: &str) -> Result<Lane, String> {
        let (rest, weight) = match spec.rsplit_once('*') {
            Some((rest, w)) => (
                rest,
                Some(
                    w.parse::<f32>()
                        .map_err(|_| format!("bad lane weight `{w}` in `{spec}`"))?,
                ),
            ),
            None => (spec, None),
        };
        let (rest, pathmax) = if let Some(rest) = rest.strip_suffix("+pm") {
            (rest, Some(true))
        } else if let Some(rest) = rest.strip_suffix("-pm") {
            (rest, Some(false))
        } else {
            (rest, None)
        };
        let (rest, degree_binding) = match rest.strip_suffix("+deg") {
            Some(rest) => (rest, true),
            None => (rest, false),
        };
        let (order, heuristic) = match rest.rsplit_once('@') {
            Some((order, heuristic)) => (order, heuristic),
            None => (rest, "ADD"),
        };
        Ok(Lane {
            name: spec.to_string(),
            flaw_order: crate::heuristics::FlawSelectionOrder::parse(order)?,
            heuristic: super::heuristic::Kind::parse(heuristic)?,
            degree_binding,
            weight,
            pathmax,
        })
    }
}

/// Search configuration.
#[derive(Debug, Clone)]
pub struct Config {
    /// Lanes expanded round-robin, one node each per round; the first plan
    /// found by any lane is returned. Empty selects [`DEFAULT_LANES`].
    pub lanes: Vec<Lane>,
    pub weight: f32,
    /// Limit on nodes generated across all lanes.
    pub node_limit: usize,
    pub time_limit: Option<Duration>,
    /// Check admissibility on the returned plan's ancestors.
    pub audit: Audit,
    /// The dead-plan test ([`super::dead`]); `None` reads
    /// `POTOROO_LFDR_DEADH2` (off when unset).
    pub dead_h2: Option<super::dead::Mode>,
}

/// A check, on every ancestor of the returned plan, that the plan's cost is
/// at least the ancestor's cost plus a ranking value. Each expanded plan
/// then keeps a record, so this is for tests and diagnosis
/// (`POTOROO_LFDR_AUDIT=1` or `=HEUR`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Audit {
    #[default]
    Off,
    /// The value its lane ranked the ancestor with.
    Lane,
    /// This ranking's value, computed for every expanded plan whatever the
    /// lane's ranking: it reaches plans an admissible search never expands.
    Shadow(super::heuristic::Kind),
}

/// The cost and audited value of an expanded plan and of its ancestors.
struct Trail {
    cost: usize,
    h: f32,
    parent: Option<Rc<Trail>>,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            lanes: Vec::new(),
            weight: 1.0,
            node_limit: usize::MAX,
            time_limit: None,
            audit: Audit::Off,
            dead_h2: None,
        }
    }
}

#[derive(Debug, Default, Clone)]
pub struct Stats {
    /// Time in heuristic evaluation, flaw selection, binding choice,
    /// refinement (with propagation), forced threats and binding
    /// feasibility, for profiling.
    pub phase: [Duration; 6],
    pub generated: usize,
    pub expanded: usize,
    pub dead: usize,
    pub max_steps: usize,
    /// Popped plans finished with their own steps, and plans raised because
    /// they cannot be ([`zero_step_completion`]).
    pub zero_found: usize,
    pub zero_raised: usize,
    pub zero_checks: usize,
    /// New-step children tried split at generation (`BINDFLAW=genh`), and
    /// those kept split because every part ranked higher.
    pub gen_split_checks: usize,
    pub gen_split_kept: usize,
    /// Single-refinement flaws applied in place at expansion
    /// (`POTOROO_LFDR_COLLAPSE=1`).
    pub collapsed: usize,
    /// Step-multiset nogoods (`POTOROO_LFDR_NOGOOD`): checks run, multisets
    /// proved unfinishable, plans raised at pop and at generation.
    pub nogood_checks: usize,
    pub nogood_dead: usize,
    pub nogood_raised: usize,
    pub nogood_hits: usize,
    pub zero_time: Duration,
    /// Link and ordering nogoods (`POTOROO_LFDR_LEARN`, [`super::learn`]):
    /// plans stored, candidate matches tried, and plans raised at pop,
    /// pruned inside the zero-step check, and raised at generation.
    pub learn_stored: usize,
    pub learn_tried: usize,
    pub learn_pop: usize,
    pub learn_dfs: usize,
    pub learn_gen: usize,
    /// Weaker plans tried at pop, and proved dead (stored in place of the
    /// popped plan).
    pub learn_tries: usize,
    pub learn_general: usize,
    pub learn_time: Duration,
    /// Popped plans that threat probing proved dead.
    pub probe_dead: usize,
    /// The lane that found the plan.
    pub solved_by: Option<String>,
    /// Whether a returned plan is cost-optimal: every lane ranks by an
    /// admissible heuristic at weight 1 (`docs/lifted-fdr-tlmcut.md`).
    pub cost_optimal: bool,
}

/// A validated, totally ordered plan: schema names and arguments.
#[derive(Debug, Clone)]
pub struct Solution {
    pub actions: Vec<(usize, Vec<Object>)>,
    pub cost: usize,
}

impl Solution {
    pub fn format(&self, domain: &Domain, problem: &Problem) -> String {
        let mut out = String::new();
        for (time, (action, args)) in self.actions.iter().enumerate() {
            let names: Vec<&str> = args
                .iter()
                .map(|o| problem.objects.object_name(Some(&domain.constants), *o))
                .collect();
            out.push_str(&format!(
                "{time}: ({} {})\n",
                domain.actions[*action].name,
                names.join(" ")
            ));
        }
        out
    }
}

pub enum Outcome {
    Solved(Solution),
    NoSolution,
    LimitReached,
}

/// The flaw a queued child refined, to rebuild it from its parent.
#[derive(Clone, Copy)]
enum Refined {
    Open(super::plan::Open),
    Threat(super::plan::Threat),
    Bind(super::binds::ClassId),
}

/// A queued plan: built, or a recipe rebuilt on pop. Recipes keep only the
/// parent (shared with siblings) and which refinement made the child; the
/// child is ranked when generated and then dropped, as the ground FDR
/// planner does for new steps. At the cluster's time/memory ratio searches
/// run out of memory long before time, so the rebuild is worth its cost.
#[derive(Clone)]
enum Entry {
    Built(Rc<Plan>),
    Recipe {
        base: Rc<Expansion>,
        choice: super::plan::Choice,
    },
    /// A recipe followed by bindings made at generation
    /// (`POTOROO_LFDR_BINDFLAW=gen`); boxed so other entries stay small.
    Split(Box<SplitRecipe>),
}

/// Bindings applied in order after a refinement: `(class, object)`.
type Binds = Vec<(super::binds::ClassId, Object)>;

#[derive(Clone)]
struct SplitRecipe {
    base: Rc<Expansion>,
    choice: super::plan::Choice,
    binds: Binds,
}

/// Most children one refinement may be split into at generation; beyond it
/// the remaining small classes stay unbound (sound, only weaker).
const GEN_BIND_CAP: usize = 64;

/// Splits `plan` on every class whose symmetry-reduced domain has at most
/// `limit` objects, smallest first, over that whole reduced domain (as
/// [`super::plan::refine_bind`] does for a binding flaw), until none is left
/// or the parts would exceed `cap`. Each part carries the bindings that
/// rebuild it from `plan`.
fn split_small(
    ctx: &Ctx,
    plan: Plan,
    limit: usize,
    cap: usize,
    only_step: Option<usize>,
) -> Vec<(Binds, Plan)> {
    let mut done = Vec::new();
    let mut work = vec![(Binds::new(), plan)];
    while let Some((binds, p)) = work.pop() {
        // With `only_step`, only that step's parameter classes.
        let mine: Option<Vec<super::binds::ClassId>> = only_step.map(|s| {
            ctx.schema_of(&p, s)
                .parameters
                .iter()
                .filter_map(|v| match p.bindings.resolve(Term::Variable(*v), s) {
                    super::binds::Resolved::Class(k) => Some(k),
                    super::binds::Resolved::Object(_) => None,
                })
                .collect()
        });
        let candidate = super::plan::binding_candidates(ctx, &p)
            .into_iter()
            .find(|(class, _, _)| mine.as_ref().is_none_or(|m| m.contains(class)))
            .filter(|(_, _, objects)| objects.len() <= limit);
        match candidate {
            Some((class, _, objects)) if done.len() + work.len() + objects.len() <= cap => {
                for (choice, child) in super::plan::refine_bind(ctx, &p, class, &objects) {
                    let super::plan::Choice::Bind(o) = choice else {
                        unreachable!("refine_bind binds")
                    };
                    let mut binds = binds.clone();
                    binds.push((class, o));
                    work.push((binds, child));
                }
            }
            _ => done.push((binds, p)),
        }
    }
    done
}

/// What siblings share: their parent and the flaw it refined.
struct Expansion {
    parent: Rc<Plan>,
    flaw: Refined,
    /// A grounding of the parent's bindings, tried first for its children.
    witness: Option<Witness>,
    /// The parent's audit record ([`Audit`]).
    trail: Option<Rc<Trail>>,
    /// The flaw had exactly one refinement (for `POTOROO_LFDR_COUNTS`).
    forced: bool,
}

pub use super::plan::Witness;

/// The outcome of a bounded joint check of a plan's binding constraints.
pub enum Feasibility {
    Witness(Witness),
    /// The budget ran out: assumed feasible.
    Unknown,
    Infeasible,
}

/// `(f, h, tie, id)` of a generated plan.
type Rank = (f32, f32, u32, u32);

struct Node {
    f: f32,
    h: f32,
    /// Tie-breaker after `h`, lower first: the plan's remaining flaws with
    /// `POTOROO_LFDR_TIE=flaws`, otherwise 0.
    tie: u32,
    id: u32,
    /// The ranking is the estimator's full one (see [`Estimator::exact`]).
    exact: bool,
    entry: Entry,
}

impl PartialEq for Node {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == std::cmp::Ordering::Equal
    }
}
impl Eq for Node {}
impl PartialOrd for Node {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Node {
    /// Max-heap: lower f, then lower h, then lower tie, then newer id first.
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        other
            .f
            .total_cmp(&self.f)
            .then(other.h.total_cmp(&self.h))
            .then(other.tie.cmp(&self.tie))
            .then(self.id.cmp(&other.id))
    }
}

/// `POTOROO_LFDR_ZEROMODE=lifted`: the zero-step check searches the
/// planner's own refinements without new steps ([`Search::zero_step_lifted`])
/// instead of grounding and linearising.
fn zero_lifted() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("POTOROO_LFDR_ZEROMODE").is_ok_and(|v| v == "lifted"))
}

/// Pops sampled before a lazy full ranking may be given up.
const LAZY_SAMPLE: u32 = 200;

/// The share of sampled pops (per mille) a lazy full ranking must raise to
/// stay on (`POTOROO_LFDR_LAZY_MIN`, default 100).
fn lazy_min_permille() -> u32 {
    static MIN: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *MIN.get_or_init(|| {
        std::env::var("POTOROO_LFDR_LAZY_MIN")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(100)
    })
}

/// Compiles and solves. Unsupported tasks are reported, not attempted.
/// Expansion counts for `POTOROO_LFDR_COUNTS=1`, printed when the search
/// ends: by refined flaw kind (open, threat, bind) and plateau (h = 0 at
/// pop), how many expansions had 0, 1, 2 or 3+ refinements, and how many of
/// the refinements added a step.
#[derive(Default)]
struct Counts {
    /// `[kind][plateau][refinements.min(3)]`.
    by_kind: [[[usize; 4]; 2]; 3],
    /// Expansions whose children all survived ranking, by count, as above.
    live: [[[usize; 4]; 2]; 3],
    children: usize,
    new_step_children: usize,
    /// Expansions whose flaw had exactly one refinement, and how many of
    /// those followed a parent whose own flaw had one (chain length >= 2).
    chained: usize,
    /// Plateau pops (h = 0) by step multiset (schema and resolved
    /// arguments per step, unbound ones as their domain, sorted).
    plateau_sets: crate::fasthash::FastMap<Vec<u32>, usize>,
}

thread_local! {
    static COUNTS: std::cell::RefCell<Option<Counts>> = const { std::cell::RefCell::new(None) };
}

fn counts_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("POTOROO_LFDR_COUNTS").is_some())
}

fn print_counts() {
    COUNTS.with(|c| {
        let Some(c) = c.borrow_mut().take() else {
            return;
        };
        let total: usize = c.by_kind.iter().flatten().flatten().sum();
        eprintln!(
            "counts: {total} expansions, {} children ({} add a step)",
            c.children, c.new_step_children
        );
        for (k, name) in ["open", "threat", "bind"].iter().enumerate() {
            for plateau in 0..2 {
                let row = c.by_kind[k][plateau];
                let live = c.live[k][plateau];
                eprintln!(
                    "counts: {name:6} {} refinements 0/1/2/3+: {:?}  live 0/1/2/3+: {:?}",
                    if plateau == 1 { "h=0 " } else { "h>0 " },
                    row,
                    live
                );
            }
        }
        eprintln!(
            "counts: one-refinement expansions whose parent's flaw also had one: {}",
            c.chained
        );
        let pops: usize = c.plateau_sets.values().sum();
        let mut sizes: Vec<usize> = c.plateau_sets.values().copied().collect();
        sizes.sort_unstable_by(|a, b| b.cmp(a));
        eprintln!(
            "counts: plateau pops {pops}, distinct step multisets {}, largest classes {:?}",
            c.plateau_sets.len(),
            &sizes[..sizes.len().min(8)]
        );
    });
}

pub fn solve(
    domain: &Domain,
    problem: &Problem,
    config: &Config,
) -> Result<(Outcome, Stats), Unsupported> {
    let task = LiftedTask::compile(domain, problem)?;
    solve_task(domain, problem, &task, config)
}

/// A lane's open list and heuristic.
struct Running<'a> {
    lane: &'a Lane,
    estimator: Estimator,
    queue: BinaryHeap<Node>,
    exhausted: bool,
    /// Lowest h popped so far, for `POTOROO_LFDR_PROGRESS`.
    best_f: std::cell::Cell<f32>,
    /// Highest f popped so far, for `POTOROO_LFDR_PROGRESS`.
    top_f: std::cell::Cell<f32>,
    /// Lazy full rankings tried and those that raised f; the lane stops
    /// trying when they rarely pay (`POTOROO_LFDR_LAZY_MIN`, per mille).
    lazy_tried: std::cell::Cell<u32>,
    lazy_raised: std::cell::Cell<u32>,
    lazy_off: std::cell::Cell<bool>,
    /// Zero-step checks run and those that hit their budget; the lane stops
    /// checking when most do (`POTOROO_LFDR_ZERO_ADAPT=N`, after N checks).
    zero_tried: std::cell::Cell<u32>,
    zero_unknown: std::cell::Cell<u32>,
    zero_off: std::cell::Cell<bool>,
    /// Preferred refinements (`POTOROO_LFDR_PREF=BOOST`, off by default):
    /// a second open list holding only the preferred children, popped in
    /// FD's alternation with the regular one. Every child stays in the
    /// regular list, so search is complete.
    pref: BinaryHeap<Node>,
    /// Alternation priorities of the regular and preferred lists.
    prio: [i64; 2],
    /// Lowest `h` generated so far: a lower one boosts the preferred list.
    pref_best_h: f32,
    /// Ids of expanded plans: a plan queued in both lists is expanded once.
    pref_done: crate::fasthash::FastSet<u32>,
}

/// The projection bound is sampled in windows of this many evaluations; a
/// window raising the ranking on under 1% of them pauses it for one
/// window's worth of generated plans, doubling with each further failed
/// window (up to 32) and reset by a window that succeeds; then it samples
/// again (the plateau it serves may come later in the search).
const PROJ_SAMPLE: usize = 5000;

/// Shared search state and knobs.
struct Search<'a, 'c> {
    ctx: &'c Ctx<'a>,
    domain: &'a Domain,
    problem: &'a Problem,
    weight: f32,
    bind_policy: BindPolicy,
    mac_budget: usize,
    trace: usize,
    /// Queue children as recipes (`POTOROO_LFDR_DEFER=0` stores them built).
    defer: bool,
    /// Keep each expansion's first-ranked child built (`POTOROO_LFDR_DEFER=best`):
    /// cheaper when that child is popped next, but in round-robin lanes it
    /// often is not, and keeping it built costs memory.
    keep_best: bool,
    /// Report each lane's f layers (`POTOROO_LFDR_PROGRESS`).
    progress: bool,
    /// Drop resolved threats at expansion (`POTOROO_LFDR_STALE=0` keeps them
    /// as one-child refinements).
    drop_stale: bool,
    force_rounds: usize,
    /// Apply a popped plan's single-refinement flaws in place, until a flaw
    /// has two or more (`POTOROO_LFDR_COLLAPSE=1`).
    collapse: bool,
    /// Drop children whose new threats include one with no resolution
    /// (`POTOROO_LFDR_NEWDEAD=0` disables).
    dead_new_threats: bool,
    /// Plans with `h` at most this get a bounded joint check of their
    /// bindings (`POTOROO_LFDR_FEAS=H[:BUDGET]`).
    feasibility_h: f32,
    feasibility_budget: usize,
    /// Check plans when popped for expansion (default) rather than every
    /// child when generated (`POTOROO_LFDR_FEASPOP=0`).
    feasibility_at_pop: bool,
    audit: Audit,
    /// Every lane is admissible at weight 1: a returned plan is claimed
    /// cost-optimal, so nothing may be dropped without proof.
    optimal: bool,
    /// The ranking audited in place of the lanes' ([`Audit::Shadow`]).
    shadow: Option<Estimator>,
    /// Expansions whose plan is printed in full (`POTOROO_LFDR_DUMP`).
    dump: Vec<usize>,
    /// Break f and h ties by fewer remaining flaws (`POTOROO_LFDR_TIE=flaws`).
    tie_flaws: bool,
    /// Step applications for [`zero_step_completion`] on a popped plan whose
    /// f equals its cost; 0 disables it (`POTOROO_LFDR_ZERO=N`).
    zero_budget: usize,
    /// Stop zero-step checks once over half of the first N hit their budget
    /// (`POTOROO_LFDR_ZERO_ADAPT=N`; 0 never stops).
    zero_adapt: u32,
    /// Zero-step check selects open conditions fail-first over existing
    /// supporters and skips new-step refinements (`POTOROO_LFDR_ZERO_FF=1`).
    zero_failfirst: bool,
    /// Step-multiset nogoods (`POTOROO_LFDR_NOGOOD=N`, budget per check; 0
    /// off): a plateau plan that no order of exactly its steps (under its
    /// bindings) finishes needs another step, as does every plan with the
    /// same steps and binding constraints ([`lifted_multiset`]); such plans
    /// are ranked f + the cheapest step cost, on generation once known.
    /// Measured negative (`findings.md`).
    nogood_budget: usize,
    /// Ground step multisets checked: `true` when no order finishes them.
    nogoods: std::cell::RefCell<crate::fasthash::FastMap<Vec<u32>, bool>>,
    /// Link and ordering nogoods (`POTOROO_LFDR_LEARN=1`, or `verify` to
    /// re-prove every hit): plans the lifted zero-step check proved have no
    /// completion with their own steps, matched against later plans with the
    /// same steps ([`super::learn`]).
    learn: Option<std::cell::RefCell<super::learn::Store>>,
    learn_verify: bool,
    /// Generalise at pop against a nogood at most this many links and
    /// orderings away; 0 off (`POTOROO_LFDR_LEARN_GENERAL=N`).
    learn_general: usize,
    /// Plans pruned inside the zero-step check by a nogood.
    learn_dfs: std::cell::Cell<usize>,
    learn_time: std::cell::Cell<Duration>,
    /// The least schema cost, by which a plan with no zero-step completion
    /// is raised; 0 when some schema is free (then it is not raised).
    min_cost: f32,
    /// A child's f is at least its parent's. `POTOROO_LFDR_PATHMAX=1` or `0`
    /// forces it on or off for every lane; unset, it is on only for lanes
    /// with an admissible heuristic at weight 1 (see [`Search::lane_pathmax`]).
    pathmax: Option<bool>,
    /// Probes for [`super::plan::probe_threats`] on each popped plan; 0
    /// disables it (`POTOROO_LFDR_PROBE=N`).
    probe_budget: usize,
    /// Split generated children on classes this small; 0 off
    /// ([`gen_bind_limit`]).
    gen_bind: usize,
    /// Split only a new step's classes, and only when every part ranks
    /// above the unsplit child (`BINDFLAW=genh[:K]`).
    gen_check: bool,
    /// Projection bound over committed steps, maxed with the lane's
    /// ranking (`POTOROO_LFDR_PROJ=N`, N patterns per plan; off by default).
    proj: Option<super::proj::Projection>,
    /// Instance-change deficit, maxed with the lane's ranking
    /// (`POTOROO_LFDR_DEFICIT=1`; off by default).
    deficit: Option<super::proj::Deficit>,
    /// Visit bound over committed readers, maxed with the lane's ranking
    /// (`POTOROO_LFDR_VISITS=1`).
    visits: Option<super::visits::Visits>,
    /// Plans with a certain no-op step of positive cost are dropped: none
    /// of their completions is optimal (`POTOROO_LFDR_NOOP=1`; off).
    noop: bool,
    /// The dead-plan test (`POTOROO_LFDR_DEADH2=pop|gen|shadow`; off).
    dead: Option<super::dead::DeadH2>,
    /// Preferred refinements and their boost (`POTOROO_LFDR_PREF=BOOST`;
    /// off when unset).
    pref_boost: Option<i64>,
}

impl Search<'_, '_> {
    /// The lane's own weight, or the search's.
    fn lane_weight(&self, lane: &Running) -> f32 {
        lane.lane.weight.unwrap_or(self.weight)
    }

    /// Path-max for this lane: its `+pm`/`-pm` suffix, else
    /// `POTOROO_LFDR_PATHMAX`, else on only for an admissible heuristic at
    /// weight 1. With an inadmissible ranking it hides the h drops a
    /// satisficing search should follow (docs/satisficing-addr.md).
    fn lane_pathmax(&self, lane: &Running) -> bool {
        lane.lane
            .pathmax
            .or(self.pathmax)
            .unwrap_or_else(|| lane.lane.heuristic.admissible() && self.lane_weight(lane) == 1.0)
    }

    /// Whether a stored nogood is entailed by `plan` (see [`super::learn`]);
    /// with `verify`, a hit is re-proved by the zero-step check.
    fn learned_dead(&self, lane: &Running, plan: &Plan) -> bool {
        let Some(store) = &self.learn else {
            return false;
        };
        if plan.complete() || store.borrow().is_empty() {
            return false;
        }
        let started = Instant::now();
        if !store.borrow().has_bucket(plan) {
            self.learn_time
                .set(self.learn_time.get() + started.elapsed());
            return false;
        }
        let index = super::learn::Index::new(self.ctx, plan);
        let hit = store.borrow_mut().matches(self.ctx, plan, &index);
        self.learn_time
            .set(self.learn_time.get() + started.elapsed());
        if hit && self.learn_verify {
            let outcome = self.zero_step_lifted_inner(lane, &Rc::new(plan.clone()), 1 << 22, false);
            assert!(
                matches!(outcome, ZeroStep::None),
                "a nogood matched a plan that is not proved dead ({})",
                match outcome {
                    ZeroStep::Found(_) => "it has a zero-step completion",
                    _ => "unknown within the budget",
                }
            );
        }
        hit
    }

    fn learn_counts(&self, stats: &mut Stats) {
        if let Some(proj) = &self.proj {
            eprintln!(
                "Lifted FDR projection: {} evaluations | {} raised | {} pauses | {} searches | {} cache hits | {:.2}s",
                proj.evaluations.get(),
                proj.raised.get(),
                proj.pauses.get(),
                proj.searches.get(),
                proj.hits.get(),
                proj.time.get().as_secs_f64()
            );
        }
        if let Some(visits) = &self.visits {
            eprintln!(
                "Lifted FDR visits: {} evaluations | {} raised | {:.2}s",
                visits.evaluations.get(),
                visits.raised.get(),
                visits.time.get().as_secs_f64()
            );
        }
        if let Some(deficit) = &self.deficit {
            eprintln!(
                "Lifted FDR deficit: {} raised | {:.2}s",
                deficit.raised.get(),
                deficit.time.get().as_secs_f64()
            );
        }
        if let Some(store) = &self.learn {
            let store = store.borrow();
            stats.learn_stored = store.stored;
            stats.learn_tried = store.tried;
            stats.learn_dfs = self.learn_dfs.get();
            stats.learn_time = self.learn_time.get();
        }
    }

    /// Whether `plan` has a completion that adds no step, by depth-first
    /// search over the planner's own refinements with new steps left out:
    /// links from existing steps or the initial state, and every threat
    /// resolution, one flaw at a time (complete, as in the main search), with
    /// the same stale-threat and forced-threat simplifications. A complete
    /// leaf is grounded and validated as the main search does. Lifted
    /// throughout: no object enumeration before a leaf. `Unknown` past
    /// `budget` plans.
    fn zero_step_lifted(&self, lane: &Running, plan: &Rc<Plan>, budget: usize) -> ZeroStep {
        self.zero_step_lifted_inner(lane, plan, budget, true)
    }

    /// As [`Self::zero_step_lifted`]; with `learned`, children a stored
    /// nogood covers are skipped (they have no zero-step completion).
    fn zero_step_lifted_inner(
        &self,
        lane: &Running,
        plan: &Rc<Plan>,
        budget: usize,
        learned: bool,
    ) -> ZeroStep {
        use super::flaws::Flaw;
        let ctx = self.ctx;
        let mut stack: Vec<Rc<Plan>> = vec![plan.clone()];
        let mut visited = 0usize;
        while let Some(p) = stack.pop() {
            if p.complete() {
                if let Some(solution) = complete(ctx, self.domain, self.problem, &p) {
                    return ZeroStep::Found(solution);
                }
                continue;
            }
            visited += 1;
            if visited > budget {
                return ZeroStep::Unknown;
            }
            // Fail first over the open conditions, counting only links from
            // existing steps and the initial state; then threats in the
            // lane's order. Any flaw choice keeps the search complete.
            let mut fewest: Option<(usize, super::plan::Open)> = None;
            if self.zero_failfirst {
                for &o in p.opens.iter() {
                    let limit = fewest.map_or(usize::MAX, |(k, _)| k);
                    let k = super::plan::count_refinements_with(ctx, &p, o, limit, false);
                    if fewest.is_none_or(|(best, _)| k < best) {
                        fewest = Some((k, o));
                        if k == 0 {
                            break;
                        }
                    }
                }
            }
            let children = match fewest {
                Some((0, _)) => continue,
                Some((_, o)) => super::plan::refine_open_with(ctx, &p, o, None, false),
                None => match super::flaws::select(ctx, &p, &lane.lane.flaw_order, &lane.estimator)
                {
                    Flaw::Dead => continue,
                    Flaw::Open(o) => refine_open(ctx, &p, o, None),
                    Flaw::Threat(t) => refine_threat(ctx, &p, t, None),
                },
            };
            for (choice, child) in children {
                if matches!(choice, super::plan::Choice::NewStep { .. }) {
                    continue;
                }
                let child = Rc::new(child);
                let child = if self.drop_stale && self.force_rounds == 0 {
                    super::plan::without_stale_threats(ctx, child)
                } else {
                    child
                };
                let child = if self.force_rounds > 0 {
                    match super::plan::force_threats(ctx, child, self.force_rounds) {
                        Some(c) => c,
                        None => continue,
                    }
                } else {
                    child
                };
                if learned && self.learned_dead(lane, &child) {
                    self.learn_dfs.set(self.learn_dfs.get() + 1);
                    continue;
                }
                stack.push(child);
            }
        }
        ZeroStep::None
    }

    /// Ranks a generated plan: `(f, h, id)`, or `None` when it is dead.
    fn evaluate(
        &self,
        lane: &Running,
        plan: &Plan,
        hint: Option<&Witness>,
        same_bindings: bool,
        stats: &mut Stats,
    ) -> Option<Rank> {
        stats.generated += 1;
        if self.mac_budget > 0 && !bindings_feasible(self.ctx, plan, self.mac_budget) {
            stats.dead += 1;
            return None;
        }
        let started = Instant::now();
        let h = lane.estimator.estimate(self.ctx, plan);
        stats.phase[0] += started.elapsed();
        if !h.is_finite() {
            stats.dead += 1;
            return None;
        }
        if h <= self.feasibility_h
            && !self.feasibility_at_pop
            && !(same_bindings && hint.is_some())
            && matches!(
                find_witness(self.ctx, plan, hint, self.feasibility_budget),
                Feasibility::Infeasible
            )
        {
            stats.dead += 1;
            return None;
        }
        if self.noop && super::proj::has_noop_step(self.ctx, plan) {
            stats.dead += 1;
            return None;
        }
        let h = match &self.proj {
            Some(proj)
                if !plan.complete()
                    && stats.generated >= proj.paused_until.get()
                    && std::env::var_os("POTOROO_LFDR_PROJ_DIAG").is_none() =>
            {
                let p = proj.bound(self.ctx, plan);
                let (mut evals, mut raised) = proj.window.get();
                evals += 1;
                if p > h {
                    proj.raised.set(proj.raised.get() + 1);
                    raised += 1;
                }
                // Pause a bound that rarely raises the ranking
                // (admissibility does not depend on it).
                if evals == PROJ_SAMPLE {
                    if raised * 100 < PROJ_SAMPLE {
                        // Pauses double while windows keep failing.
                        let failed = proj.failed.get().min(5);
                        proj.failed.set(failed + 1);
                        proj.paused_until
                            .set(stats.generated + (PROJ_SAMPLE << failed));
                        proj.pauses.set(proj.pauses.get() + 1);
                        if self.progress {
                            eprintln!("projection paused: {raised} of {PROJ_SAMPLE} raised");
                        }
                    }
                    if raised * 100 >= PROJ_SAMPLE {
                        proj.failed.set(0);
                    }
                    (evals, raised) = (0, 0);
                }
                proj.window.set((evals, raised));
                if !p.is_finite() {
                    stats.dead += 1;
                    return None;
                }
                h.max(p)
            }
            _ => h,
        };
        let h = match &self.deficit {
            Some(deficit) if !plan.complete() => {
                let d = deficit.bound(self.ctx, plan);
                if d > h {
                    deficit.raised.set(deficit.raised.get() + 1);
                }
                h.max(d)
            }
            _ => h,
        };
        let h = match &self.visits {
            Some(visits) if !plan.complete() => {
                let v = visits.bound(self.ctx, plan);
                if v > h {
                    visits.raised.set(visits.raised.get() + 1);
                }
                h.max(v)
            }
            _ => h,
        };
        let tie = if self.tie_flaws {
            (plan.num_opens + plan.num_threats) as u32
        } else {
            0
        };
        // A known unfinishable step multiset (`nogood_budget`).
        let h = if self.nogood_budget > 0
            && h <= 0.0
            && self.min_cost > 0.0
            && !plan.complete()
            && self.nogoods.borrow().get(&lifted_multiset(self.ctx, plan)) == Some(&true)
        {
            stats.nogood_hits += 1;
            h + self.min_cost
        } else {
            h
        };
        // A plan a learned nogood covers needs another step.
        let h = if self.learn.is_some()
            && h < self.min_cost
            && self.min_cost > 0.0
            && self.learned_dead(lane, plan)
        {
            stats.learn_gen += 1;
            self.min_cost
        } else {
            h
        };
        Some((
            plan.cost as f32 + self.lane_weight(lane) * h,
            h,
            tie,
            stats.generated as u32,
        ))
    }

    /// Pops the next plan: from the regular list, or, with preferred
    /// refinements, from whichever list has the lower priority (the regular
    /// one on ties), skipping plans already expanded from the other list.
    fn pop(&self, lane: &mut Running) -> Option<Node> {
        if self.pref_boost.is_none() {
            return lane.queue.pop();
        }
        loop {
            let which = match (lane.queue.is_empty(), lane.pref.is_empty()) {
                (true, true) => return None,
                (false, true) => 0,
                (true, false) => 1,
                (false, false) => usize::from(lane.prio[1] < lane.prio[0]),
            };
            let node = if which == 0 {
                lane.queue.pop()
            } else {
                lane.pref.pop()
            }
            .expect("non-empty list");
            if lane.pref_done.contains(&node.id) {
                continue;
            }
            lane.prio[which] += 1;
            return Some(node);
        }
    }

    fn enqueue(lane: &mut Running, (f, h, tie, id): Rank, entry: Entry) {
        // Grow a large queue by an eighth rather than doubling it.
        if lane.queue.len() == lane.queue.capacity() && lane.queue.capacity() >= 1 << 16 {
            lane.queue.reserve_exact(lane.queue.capacity() / 8);
        }
        lane.queue.push(Node {
            f,
            h,
            tie,
            id,
            exact: false,
            entry,
        });
    }

    fn push(&self, lane: &mut Running, plan: Plan, stats: &mut Stats) {
        if let Some(rank) = self.evaluate(lane, &plan, None, false, stats) {
            Self::enqueue(lane, rank, Entry::Built(Rc::new(plan)));
        }
    }

    /// Expands the lane's best node: a solution, or `None`.
    fn expand(&self, lane: &mut Running, stats: &mut Stats) -> Option<Solution> {
        let Some(node) = self.pop(lane) else {
            lane.exhausted = true;
            return None;
        };
        let ctx = self.ctx;
        stats.expanded += 1;
        if self.progress && node.f > lane.top_f.get() {
            lane.top_f.set(node.f);
            eprintln!(
                "layer [{}] f={} expanded={} generated={}",
                lane.lane.name, node.f, stats.expanded, stats.generated
            );
        }
        if self.progress && node.h < lane.best_f.get() {
            lane.best_f.set(node.h);
            eprintln!(
                "progress [{}] f={} h={} expanded={} generated={} queued={}",
                lane.lane.name,
                node.f,
                node.h,
                stats.expanded,
                stats.generated,
                lane.queue.len()
            );
        }
        // A child that only added an ordering keeps its parent's bindings,
        // and so its solution.
        let parent_trail = match &node.entry {
            Entry::Recipe { base, .. } => base.trail.clone(),
            Entry::Split(split) => split.base.trail.clone(),
            Entry::Built(_) => None,
        };
        let parent_forced = match &node.entry {
            Entry::Recipe { base, .. } => base.forced,
            Entry::Split(split) => split.base.forced,
            Entry::Built(_) => false,
        };
        let (parent_witness, same_bindings) = match &node.entry {
            Entry::Recipe { base, choice } => (
                base.witness.clone(),
                matches!(
                    choice,
                    super::plan::Choice::Demote
                        | super::plan::Choice::Promote
                        | super::plan::Choice::Drop
                ),
            ),
            Entry::Split(split) => (split.base.witness.clone(), false),
            Entry::Built(_) => (None, false),
        };
        let plan = match &node.entry {
            Entry::Built(plan) => plan.clone(),
            Entry::Split(split) => {
                let started = Instant::now();
                let mut rebuilt = rebuild(ctx, &split.base.parent, split.base.flaw, split.choice);
                for &(class, o) in &split.binds {
                    rebuilt = rebuilt.and_then(|p| {
                        super::plan::refine_bind(ctx, &p, class, &[o])
                            .pop()
                            .map(|(_, c)| c)
                    });
                }
                stats.phase[3] += started.elapsed();
                match rebuilt {
                    Some(plan) => Rc::new(plan),
                    None => {
                        assert!(!self.optimal, "a queued split recipe must rebuild");
                        debug_assert!(false, "a queued split recipe must rebuild");
                        return None;
                    }
                }
            }
            Entry::Recipe { base, choice } => {
                let started = Instant::now();
                let rebuilt = rebuild(ctx, &base.parent, base.flaw, *choice);
                stats.phase[3] += started.elapsed();
                match rebuilt {
                    Some(plan) => Rc::new(plan),
                    None => {
                        // Dropping the plan silently would void an
                        // optimality claim.
                        assert!(!self.optimal, "a queued recipe must rebuild");
                        debug_assert!(false, "a queued recipe must rebuild");
                        return None;
                    }
                }
            }
        };
        // Threats that orderings or bindings have since resolved are dropped
        // here in one pass, rather than each costing a search node.
        // (Forcing drops stale threats too.)
        let plan = if self.drop_stale && self.force_rounds == 0 {
            super::plan::without_stale_threats(ctx, plan)
        } else {
            plan
        };
        // Forced threats are resolved in place (`POTOROO_LFDR_FORCE=N` rounds,
        // 0 to keep them as search nodes).
        let plan = if self.force_rounds > 0 {
            let started = Instant::now();
            let forced = super::plan::force_threats(ctx, plan, self.force_rounds);
            stats.phase[4] += started.elapsed();
            match forced {
                Some(plan) => plan,
                None => {
                    stats.dead += 1;
                    return None;
                }
            }
        } else {
            plan
        };
        let plan = if self.probe_budget > 0 && !plan.threats.is_none() {
            let started = Instant::now();
            let probed =
                super::plan::probe_threats(ctx, plan, self.probe_budget, self.force_rounds.max(1));
            stats.phase[4] += started.elapsed();
            match probed {
                Some(plan) => plan,
                None => {
                    stats.dead += 1;
                    stats.probe_dead += 1;
                    return None;
                }
            }
        } else {
            plan
        };
        // Forced refinements in place: a flaw with exactly one refinement
        // has one child, whose completions are exactly this plan's, so the
        // child replaces the plan without a node or an evaluation. Only
        // refinements that add no step, so the cost and the popped f (a lower
        // bound on the same completions) stay valid for the checks below. Repeated until a flaw has two or more refinements
        // (kept for below) or the plan is complete.
        let mut plan = plan;
        let mut pending = None;
        let mut collapsed = 0;
        if self.collapse {
            while !plan.complete() {
                let started = Instant::now();
                let selected =
                    super::flaws::select(ctx, &plan, &lane.lane.flaw_order, &lane.estimator);
                stats.phase[1] += started.elapsed();
                let started = Instant::now();
                let binding = choose_binding(
                    ctx,
                    &plan,
                    &selected,
                    self.bind_policy,
                    lane.lane.degree_binding,
                );
                stats.phase[2] += started.elapsed();
                let started = Instant::now();
                let (refined, children) = refine_selected(ctx, &plan, &selected, &binding);
                stats.phase[3] += started.elapsed();
                // Only refinements that add no step: the plan's cost, and so
                // the popped f as its bound, stays the same.
                let adds_step = children
                    .iter()
                    .any(|(c, _)| matches!(c, super::plan::Choice::NewStep { .. }));
                if children.len() != 1 || adds_step || collapsed >= COLLAPSE_LIMIT {
                    pending = Some((selected, binding, refined, children));
                    break;
                }
                let (_, child) = children.into_iter().next().expect("one child");
                if self.dead_new_threats && super::plan::new_threat_dead(ctx, &child, &plan, 64) {
                    stats.dead += 1;
                    return None;
                }
                let child = Rc::new(child);
                let child = if self.drop_stale && self.force_rounds == 0 {
                    super::plan::without_stale_threats(ctx, child)
                } else {
                    child
                };
                plan = if self.force_rounds > 0 {
                    let started = Instant::now();
                    let forced = super::plan::force_threats(ctx, child, self.force_rounds);
                    stats.phase[4] += started.elapsed();
                    match forced {
                        Some(plan) => plan,
                        None => {
                            stats.dead += 1;
                            return None;
                        }
                    }
                } else {
                    child
                };
                collapsed += 1;
            }
            stats.collapsed += collapsed;
        }
        // The bindings may have changed: no inherited witness.
        // (The old witness stays a hint; `find_witness` checks it.)
        let same_bindings = same_bindings && collapsed == 0;
        debug_assert!(plan.cost as f32 <= node.f + 1e-4);
        stats.max_steps = stats.max_steps.max(plan.num_steps());
        // The audit record of this plan: the value it was ranked with, or
        // the shadow ranking's.
        let trail = match self.audit {
            Audit::Off => None,
            Audit::Lane => Some(node.h),
            Audit::Shadow(_) => self
                .shadow
                .as_ref()
                .map(|shadow| shadow.estimate(ctx, &plan)),
        }
        .map(|h| {
            Rc::new(Trail {
                cost: plan.cost,
                h,
                parent: parent_trail,
            })
        });
        // Lazy ranking: a plan ranked cheaply on generation gets the full
        // ranking now; when that raises f, it goes back (not an expansion).
        if !node.exact && !plan.complete() && !lane.lazy_off.get() {
            let started = Instant::now();
            let exact = lane.estimator.exact(ctx, &plan);
            stats.phase[0] += started.elapsed();
            if let Some(h) = exact {
                let tried = lane.lazy_tried.get() + 1;
                lane.lazy_tried.set(tried);
                if h > node.h + 1e-4 {
                    lane.lazy_raised.set(lane.lazy_raised.get() + 1);
                }
                // After a sample, give up on a ranking that rarely raises f.
                if tried == LAZY_SAMPLE
                    && lane.lazy_raised.get() * 1000 < tried * lazy_min_permille()
                {
                    lane.lazy_off.set(true);
                    if self.progress {
                        eprintln!(
                            "lazy [{}] off: {} of {} raised",
                            lane.lane.name,
                            lane.lazy_raised.get(),
                            tried
                        );
                    }
                }
                if !h.is_finite() {
                    stats.dead += 1;
                    stats.expanded -= 1;
                    return None;
                }
                let f = plan.cost as f32 + self.lane_weight(lane) * h;
                if f > node.f + 1e-4 {
                    stats.expanded -= 1;
                    lane.queue.push(Node {
                        f,
                        h,
                        tie: node.tie,
                        id: node.id,
                        exact: true,
                        entry: Entry::Built(plan),
                    });
                    return None;
                }
            }
        }
        // The dead-plan test at pop (`POTOROO_LFDR_DEADH2=pop|shadow`).
        if let Some(dead) = &self.dead {
            if dead.mode != super::dead::Mode::Gen && !plan.complete() && dead.is_dead(ctx, &plan) {
                if dead.mode == super::dead::Mode::Pop {
                    stats.dead += 1;
                    return None;
                }
                dead.flag(node.id);
            }
        }
        // Step-multiset nogood: a plateau plan with ground steps, checked
        // once per multiset with orderings and links ignored. Finished: a
        // solution of cost f. Unfinishable: every plan with these steps needs
        // another, so it goes back at f + the cheapest step cost.
        if self.nogood_budget > 0 && node.f <= plan.cost as f32 && !plan.complete() {
            {
                let key = lifted_multiset(ctx, &plan);
                let known = self.nogoods.borrow().get(&key).copied();
                let dead = match known {
                    Some(dead) => dead,
                    None => {
                        let started = Instant::now();
                        let outcome = zero_step_sequence(
                            ctx,
                            self.domain,
                            self.problem,
                            &plan,
                            self.nogood_budget,
                            true,
                        );
                        stats.zero_time += started.elapsed();
                        stats.nogood_checks += 1;
                        match outcome {
                            ZeroStep::Found(solution) => {
                                self.shadow_solution(node.id);
                                return Some(solution);
                            }
                            ZeroStep::None => {
                                stats.nogood_dead += 1;
                                self.nogoods.borrow_mut().insert(key, true);
                                true
                            }
                            ZeroStep::Unknown => {
                                self.nogoods.borrow_mut().insert(key, false);
                                false
                            }
                        }
                    }
                };
                if dead && self.min_cost > 0.0 {
                    stats.nogood_raised += 1;
                    lane.queue.push(Node {
                        f: node.f + self.min_cost,
                        h: node.h + self.min_cost,
                        tie: node.tie,
                        id: node.id,
                        exact: node.exact,
                        entry: Entry::Built(plan),
                    });
                    return None;
                }
            }
        }
        // A plan the ranking says needs nothing more: try to finish it with
        // its own steps. Found, it is a solution of cost f, and f is the
        // least in the queue. Proved impossible, every completion adds a step
        // of positive cost, so the plan goes back at f + that cost.
        if self.zero_budget > 0
            && !lane.zero_off.get()
            && node.f <= plan.cost as f32
            && !plan.complete()
        {
            if std::env::var_os("POTOROO_LFDR_LEARN_DIAG").is_some() {
                if let Some(store) = &self.learn {
                    let index = super::learn::Index::new(ctx, &plan);
                    let (size, best) = store.borrow().nearest(ctx, &plan, &index);
                    eprintln!(
                        "learn-diag bucket={size} links={} steps={} nearest={best:?}",
                        index_links(&plan),
                        plan.num_steps()
                    );
                }
            }
            if self.min_cost > 0.0 && self.learned_dead(lane, &plan) {
                stats.learn_pop += 1;
                lane.queue.push(Node {
                    f: node.f + self.min_cost,
                    h: node.h + self.min_cost,
                    tie: node.tie,
                    id: node.id,
                    exact: node.exact,
                    entry: Entry::Built(plan),
                });
                return None;
            }
            // Generalise: prove a weaker plan dead in place of this one.
            if self.learn_general > 0 && self.min_cost > 0.0 && zero_lifted() {
                if let Some(store) = &self.learn {
                    let started = Instant::now();
                    let index = super::learn::Index::new(ctx, &plan);
                    let weaker =
                        store
                            .borrow_mut()
                            .generalise(ctx, &plan, &index, self.learn_general);
                    self.learn_time
                        .set(self.learn_time.get() + started.elapsed());
                    if let Some((weaker, k)) = weaker {
                        let weaker = Rc::new(weaker);
                        let started = Instant::now();
                        let outcome = self.zero_step_lifted(lane, &weaker, self.zero_budget);
                        stats.zero_time += started.elapsed();
                        stats.learn_tries += 1;
                        match outcome {
                            // Same steps and cost as this plan, f the least.
                            ZeroStep::Found(solution) => {
                                self.shadow_solution(node.id);
                                return Some(solution);
                            }
                            ZeroStep::None => {
                                stats.learn_general += 1;
                                store.borrow_mut().replace(ctx, &plan, k, weaker);
                                lane.queue.push(Node {
                                    f: node.f + self.min_cost,
                                    h: node.h + self.min_cost,
                                    tie: node.tie,
                                    id: node.id,
                                    exact: node.exact,
                                    entry: Entry::Built(plan),
                                });
                                return None;
                            }
                            ZeroStep::Unknown => {}
                        }
                    }
                }
            }
            let started = Instant::now();
            let outcome = if zero_lifted() {
                self.zero_step_lifted(lane, &plan, self.zero_budget)
            } else {
                zero_step_completion(ctx, self.domain, self.problem, &plan, self.zero_budget)
            };
            stats.zero_time += started.elapsed();
            stats.zero_checks += 1;
            if self.zero_adapt > 0 {
                lane.zero_tried.set(lane.zero_tried.get() + 1);
                if matches!(outcome, ZeroStep::Unknown) {
                    lane.zero_unknown.set(lane.zero_unknown.get() + 1);
                }
                if lane.zero_tried.get() >= self.zero_adapt
                    && 2 * lane.zero_unknown.get() > lane.zero_tried.get()
                {
                    lane.zero_off.set(true);
                }
            }
            match outcome {
                ZeroStep::Found(solution) => {
                    stats.zero_found += 1;
                    self.shadow_solution(node.id);
                    return Some(solution);
                }
                ZeroStep::None if self.min_cost > 0.0 => {
                    stats.zero_raised += 1;
                    // Diagnostics: `POTOROO_LFDR_DUMPZERO=F,EVERY` prints
                    // every EVERY-th plan raised at f >= F.
                    if let Ok(spec) = std::env::var("POTOROO_LFDR_DUMPZERO") {
                        let (f, every) = spec.split_once(',').unwrap_or((&spec, "1"));
                        let (f, every): (f32, usize) =
                            (f.parse().unwrap_or(0.0), every.parse().unwrap_or(1));
                        if node.f >= f && stats.zero_raised.is_multiple_of(every.max(1)) {
                            eprintln!(
                                "zero-raised f={} cost={} steps={} opens={} threats={} proj={:?}",
                                node.f,
                                plan.cost,
                                plan.num_steps(),
                                plan.num_opens,
                                plan.num_threats,
                                self.proj.as_ref().map(|p| p.bound(ctx, &plan))
                            );
                            self.dump_plan(&plan);
                        }
                    }
                    if let Some(store) = &self.learn {
                        if zero_lifted() {
                            store.borrow_mut().insert(ctx, plan.clone());
                        }
                    }
                    lane.queue.push(Node {
                        f: node.f + self.min_cost,
                        h: node.h + self.min_cost,
                        tie: node.tie,
                        id: node.id,
                        exact: node.exact,
                        entry: Entry::Built(plan),
                    });
                    return None;
                }
                ZeroStep::None | ZeroStep::Unknown => {}
            }
        }
        if plan.complete() {
            if let Some(solution) = complete(ctx, self.domain, self.problem, &plan) {
                let mut link = trail.as_ref();
                while let Some(record) = link {
                    assert!(
                        record.cost as f32 + record.h <= solution.cost as f32,
                        "inadmissible: an ancestor of cost {} is ranked {} but the plan below it costs {}",
                        record.cost,
                        record.h,
                        solution.cost
                    );
                    link = record.parent.as_ref();
                }
                self.shadow_solution(node.id);
                return Some(solution);
            }
            stats.dead += 1;
            return None;
        }
        // The plan's binding solution, for its children to start from; with
        // `feasibility_at_pop` a plan without one is dead.
        let started = Instant::now();
        let witness = if self.feasibility_h >= 0.0 && node.h <= self.feasibility_h {
            if same_bindings && parent_witness.is_some() {
                parent_witness
            } else {
                match find_witness(ctx, &plan, parent_witness.as_ref(), self.feasibility_budget) {
                    Feasibility::Witness(w) => Some(w),
                    Feasibility::Unknown => None,
                    Feasibility::Infeasible => {
                        if self.feasibility_at_pop {
                            stats.dead += 1;
                            return None;
                        }
                        None
                    }
                }
            }
        } else {
            None
        };
        stats.phase[5] += started.elapsed();
        let started = Instant::now();
        lane.estimator.begin_expansion(ctx, &plan);
        stats.phase[1] += started.elapsed();
        let (selected, binding, pending) = match pending {
            Some((selected, binding, refined, children)) => {
                (selected, binding, Some((refined, children)))
            }
            None => {
                let started = Instant::now();
                let selected =
                    super::flaws::select(ctx, &plan, &lane.lane.flaw_order, &lane.estimator);
                stats.phase[1] += started.elapsed();
                let started = Instant::now();
                let binding = choose_binding(
                    ctx,
                    &plan,
                    &selected,
                    self.bind_policy,
                    lane.lane.degree_binding,
                );
                stats.phase[2] += started.elapsed();
                (selected, binding, None)
            }
        };
        if dup_diag() {
            dup_diag_record(ctx, &plan, node.f);
        }
        if stats.expanded <= self.trace {
            self.trace_node(lane, &node, &plan, &selected, &binding);
            if self.dump.contains(&stats.expanded) {
                self.dump_plan(&plan);
                if let super::flaws::Flaw::Threat(t) = &selected {
                    let b = &plan.bindings;
                    let g = ctx.assignment(&plan, t.step(), t.assign);
                    let f = ctx.condition(&plan, t.link.consumer(), t.link.cond);
                    eprintln!(
                        "  threat: writer inv {:?} vs link inv {:?}; definite={}",
                        g.inv
                            .iter()
                            .map(|x| b.resolve(*x, t.step()))
                            .collect::<Vec<_>>(),
                        f.inv
                            .iter()
                            .map(|x| b.resolve(*x, t.link.consumer()))
                            .collect::<Vec<_>>(),
                        super::plan::definite(ctx, &plan, t)
                    );
                }
            }
        }
        let started = Instant::now();
        let (refined, children) = match pending {
            Some(done) => done,
            None => refine_selected(ctx, &plan, &selected, &binding),
        };
        stats.phase[3] += started.elapsed();
        let refinements = children.len();
        let new_steps = children
            .iter()
            .filter(|(c, _)| matches!(c, super::plan::Choice::NewStep { .. }))
            .count();
        if self.pref_boost.is_some() {
            lane.pref_done.insert(node.id);
        }
        let base = Rc::new(Expansion {
            parent: plan.clone(),
            flaw: refined,
            witness,
            trail,
            forced: refinements == 1,
        });
        let mut ranked: Vec<(Rank, super::plan::Choice, Binds, Plan)> =
            Vec::with_capacity(children.len());
        for (choice, child) in children {
            if self.dead_new_threats && super::plan::new_threat_dead(ctx, &child, &plan, 64) {
                stats.generated += 1;
                stats.dead += 1;
                continue;
            }
            let same = matches!(
                choice,
                super::plan::Choice::Demote
                    | super::plan::Choice::Promote
                    | super::plan::Choice::Drop
            );
            // Binding at generation: small classes are split before ranking,
            // over their whole (symmetry-reduced) domain.
            let mut ranked_unsplit = None;
            let parts = if self.gen_bind > 0 && self.gen_check {
                // Only a new step's classes, kept split only when every part
                // ranks above the unsplit child (either is sound).
                if matches!(choice, super::plan::Choice::NewStep { .. }) {
                    let parts = split_small(
                        ctx,
                        child.clone(),
                        self.gen_bind,
                        GEN_BIND_CAP,
                        Some(child.num_steps()),
                    );
                    if parts.len() > 1 {
                        let whole =
                            self.evaluate(lane, &child, base.witness.as_ref(), false, stats);
                        let ranks: Vec<Option<Rank>> = parts
                            .iter()
                            .map(|(_, p)| {
                                self.evaluate(lane, p, base.witness.as_ref(), false, stats)
                            })
                            .collect();
                        let least = ranks
                            .iter()
                            .map(|r| r.map_or(f32::INFINITY, |r| r.1))
                            .fold(f32::INFINITY, f32::min);
                        match whole {
                            Some(w) if least <= w.1 + 1e-4 => {
                                ranked_unsplit = Some((vec![Some(w)], vec![(Vec::new(), child)]));
                            }
                            _ => ranked_unsplit = Some((ranks, parts)),
                        }
                        stats.gen_split_checks += 1;
                        stats.gen_split_kept +=
                            usize::from(ranked_unsplit.as_ref().is_some_and(|(_, p)| p.len() > 1));
                        Vec::new()
                    } else {
                        parts
                    }
                } else {
                    vec![(Vec::new(), child)]
                }
            } else if self.gen_bind > 0 && !same {
                split_small(ctx, child, self.gen_bind, GEN_BIND_CAP, None)
            } else {
                vec![(Vec::new(), child)]
            };
            if let Some((ranks, parts)) = ranked_unsplit {
                for (rank, (binds, child)) in ranks.into_iter().zip(parts) {
                    let rank = rank.map(|(f, h, tie, id)| {
                        if self.lane_pathmax(lane) {
                            (f.max(node.f), h, tie, id)
                        } else {
                            (f, h, tie, id)
                        }
                    });
                    if stats.expanded <= self.trace {
                        eprintln!(
                            "  child {:?} bind {binds:?} (checked): {}",
                            choice,
                            rank.map_or("dead".to_string(), |r| format!("f={} h={}", r.0, r.1))
                        );
                    }
                    if let Some(rank) = rank {
                        if self.dead_child(&child) {
                            stats.dead += 1;
                            continue;
                        }
                        ranked.push((rank, choice, binds, child));
                    }
                }
                continue;
            }
            for (binds, child) in parts {
                // Path-max: the child's completions are completions of this
                // plan, so its f is at least this plan's.
                let same = same && binds.is_empty();
                let rank = self
                    .evaluate(lane, &child, base.witness.as_ref(), same, stats)
                    .map(|(f, h, tie, id)| {
                        if self.lane_pathmax(lane) {
                            (f.max(node.f), h, tie, id)
                        } else {
                            (f, h, tie, id)
                        }
                    });
                if stats.expanded <= self.trace {
                    eprintln!(
                        "  child {:?}{}: {}",
                        choice,
                        if binds.is_empty() {
                            String::new()
                        } else {
                            format!(" bind {binds:?}")
                        },
                        rank.map_or("dead".to_string(), |r| format!("f={} h={}", r.0, r.1))
                    );
                }
                if let Some(rank) = rank {
                    if self.dead_child(&child) {
                        stats.dead += 1;
                        continue;
                    }
                    ranked.push((rank, choice, binds, child));
                }
            }
        }
        if let Some(dead) = self
            .dead
            .as_ref()
            .filter(|d| d.mode == super::dead::Mode::Shadow)
        {
            for (rank, _, _, _) in &ranked {
                dead.record_parent(rank.3, node.id);
            }
        }
        if counts_on() {
            let kind = match refined {
                Refined::Open(_) => 0,
                Refined::Threat(_) => 1,
                Refined::Bind(_) => 2,
            };
            let plateau = usize::from(node.h <= 0.0);
            let live = ranked.len();
            COUNTS.with(|c| {
                let mut c = c.borrow_mut();
                let c = c.get_or_insert_with(Counts::default);
                c.by_kind[kind][plateau][refinements.min(3)] += 1;
                c.live[kind][plateau][live.min(3)] += 1;
                c.children += refinements;
                c.new_step_children += new_steps;
                c.chained += usize::from(refinements == 1 && parent_forced);
                if plateau == 1 {
                    *c.plateau_sets.entry(step_multiset(ctx, &plan)).or_insert(0) += 1;
                }
            });
        }
        // The child the queue would pop first among these may be popped next:
        // optionally keep it built, and only the rest as recipes.
        let first = ranked
            .iter()
            .enumerate()
            .min_by(|(_, (a, _, _, _)), (_, (b, _, _, _))| {
                a.0.total_cmp(&b.0)
                    .then(a.1.total_cmp(&b.1))
                    .then(a.2.cmp(&b.2))
                    .then(b.3.cmp(&a.3))
            })
            .map(|(i, _)| i);
        // Preferred children: every link and every threat or binding
        // resolution, and the new steps ranked best among the new steps (the
        // heuristic's own choice of achiever, as FD's helpful actions are
        // the relaxed plan's).
        let best_new = ranked
            .iter()
            .filter(|(_, c, _, _)| matches!(c, super::plan::Choice::NewStep { .. }))
            .map(|(r, _, _, _)| r.1)
            .fold(f32::INFINITY, f32::min);
        if let Some(boost) = self.pref_boost {
            let least = ranked
                .iter()
                .map(|(r, _, _, _)| r.1)
                .fold(f32::INFINITY, f32::min);
            if least < lane.pref_best_h {
                if lane.pref_best_h.is_finite() {
                    lane.prio[1] -= boost;
                }
                lane.pref_best_h = least;
            }
        }
        for (i, (rank, choice, binds, child)) in ranked.into_iter().enumerate() {
            let preferred = self.pref_boost.is_some()
                && (!matches!(choice, super::plan::Choice::NewStep { .. })
                    || rank.1 <= best_new + 1e-4);
            // A built child has no parent record, so the audit keeps recipes.
            let recipe =
                self.audit != Audit::Off || (self.defer && !(self.keep_best && Some(i) == first));
            let entry = if recipe && !binds.is_empty() {
                Entry::Split(Box::new(SplitRecipe {
                    base: base.clone(),
                    choice,
                    binds,
                }))
            } else if recipe {
                Entry::Recipe {
                    base: base.clone(),
                    choice,
                }
            } else {
                Entry::Built(Rc::new(child))
            };
            if preferred {
                lane.pref.push(Node {
                    f: rank.0,
                    h: rank.1,
                    tie: rank.2,
                    id: rank.3,
                    exact: false,
                    entry: entry.clone(),
                });
            }
            Self::enqueue(lane, rank, entry);
        }
        None
    }

    /// Whether the dead-plan test, at generation, proves `child` dead.
    fn dead_child(&self, child: &Plan) -> bool {
        self.dead.as_ref().is_some_and(|d| {
            d.mode == super::dead::Mode::Gen && !child.complete() && d.is_dead(self.ctx, child)
        })
    }

    /// Shadow lineage: reports how many ancestors of a returned plan (popped
    /// as `id`) the dead-plan test flagged; there must be none.
    fn shadow_solution(&self, id: u32) {
        if let Some(dead) = self
            .dead
            .as_ref()
            .filter(|d| d.mode == super::dead::Mode::Shadow)
        {
            let (len, hit) = dead.chain_report(id);
            eprintln!("lfdr-deadh2 shadow: solution chain {len} plans, {hit} flagged");
        }
    }

    /// Prints a plan's steps with resolved arguments, its links and the
    /// steps' order (`POTOROO_LFDR_DUMP=N,M` with `POTOROO_TRACE`).
    fn dump_plan(&self, plan: &Plan) {
        let ctx = self.ctx;
        let name = |t: Term| match t {
            Term::Object(o) => self
                .problem
                .objects
                .object_name(Some(&self.domain.constants), o)
                .to_string(),
            Term::Variable(v) => format!("?{}", v.0),
        };
        for s in 1..=plan.num_steps() {
            let schema = ctx.schema_of(plan, s);
            let args: Vec<String> = schema
                .parameters
                .iter()
                .map(|v| {
                    let t = Term::Variable(*v);
                    match plan.bindings.resolve(t, s) {
                        super::binds::Resolved::Object(o) => name(Term::Object(o)),
                        super::binds::Resolved::Class(k) => {
                            format!("c{}{{{}}}", k, plan.bindings.domain(k).len())
                        }
                    }
                })
                .collect();
            let after: Vec<usize> = (1..=plan.num_steps())
                .filter(|&p| {
                    p != s
                        && !plan
                            .orderings
                            .possibly_before(s, StepTime::AtEnd, p, StepTime::AtStart)
                })
                .collect();
            eprintln!(
                "  step {s}: {}({}) after {:?}",
                schema.name,
                args.join(" "),
                after
            );
        }
        for link in chain::iter(&plan.links) {
            eprintln!(
                "  link {} -> {} cond {}",
                link.producer(),
                link.consumer(),
                link.cond
            );
        }
    }

    fn trace_node(
        &self,
        lane: &Running,
        node: &Node,
        plan: &Plan,
        selected: &super::flaws::Flaw,
        binding: &Option<(super::binds::ClassId, Vec<Object>)>,
    ) {
        let ctx = self.ctx;
        let describe = |consumer: usize, f: &super::task::LFact| {
            let resolve = |t: &Term| plan.bindings.binding(*t, consumer);
            let resolved = super::task::LFact {
                var: f.var,
                inv: f.inv.iter().map(resolve).collect(),
                value: match &f.value {
                    super::task::LValue::None => super::task::LValue::None,
                    super::task::LValue::Part { part, args } => super::task::LValue::Part {
                        part: *part,
                        args: args.iter().map(resolve).collect(),
                    },
                },
            };
            ctx.task.fact_name(self.domain, self.problem, &resolved)
        };
        let flaw = match (binding, selected) {
            (Some((class, objects)), _) => {
                format!("bind class {} over {} objects", class, objects.len())
            }
            (None, super::flaws::Flaw::Open(o)) => {
                let name = if o.consumer() == super::plan::GOAL_ID {
                    "goal".to_string()
                } else {
                    ctx.schema_of(plan, o.consumer()).name.clone()
                };
                format!(
                    "open {} for {}@{}",
                    describe(o.consumer(), ctx.condition(plan, o.consumer(), o.cond)),
                    name,
                    o.consumer()
                )
            }
            (None, super::flaws::Flaw::Threat(t)) => format!(
                "threat step {} ({}) on {}",
                t.step(),
                ctx.schema_of(plan, t.step()).name,
                describe(
                    t.link.consumer(),
                    ctx.condition(plan, t.link.consumer(), t.link.cond)
                )
            ),
            (None, super::flaws::Flaw::Dead) => "dead".to_string(),
        };
        eprintln!(
            "expand [{}] f={} h={} cost={} steps={} opens={} threats={} | {}",
            lane.lane.name,
            node.f,
            node.h,
            plan.cost,
            plan.num_steps(),
            plan.num_opens,
            plan.num_threats,
            flaw
        );
    }
}

pub fn solve_task(
    domain: &Domain,
    problem: &Problem,
    task: &LiftedTask,
    config: &Config,
) -> Result<(Outcome, Stats), Unsupported> {
    let global = GlobalTypes(task.var_types.clone());
    let types = TypeContext {
        types: &domain.types,
        objects: &problem.objects,
        constants: &domain.constants,
        step_vars: &global,
    };
    let mut ctx = Ctx::new(task, types);
    if std::env::var("POTOROO_LFDR_SYM").map_or(true, |v| v != "0") {
        let symmetries = crate::symmetry::ObjectSymmetries::compute(domain, problem);
        if !symmetries.is_empty() {
            ctx.symmetries = Some(Rc::new(symmetries));
        }
    }
    let ctx = ctx;
    let mut stats = Stats::default();
    if task.unsolvable {
        return Ok((Outcome::NoSolution, stats));
    }
    let Some(root) = Plan::initial(&ctx) else {
        return Ok((Outcome::NoSolution, stats));
    };
    let defaults: Vec<Lane>;
    let lanes: &[Lane] = if config.lanes.is_empty() {
        defaults = DEFAULT_LANES
            .iter()
            .map(|l| Lane::parse(l).expect("valid default lane"))
            .collect();
        &defaults
    } else {
        &config.lanes
    };
    // Joint binding feasibility: on by default for every plan expanded;
    // `POTOROO_LFDR_FEAS=off` disables it, `=H[:BUDGET]` limits it to plans
    // with `h <= H`.
    let feas: (f32, usize) = match std::env::var("POTOROO_LFDR_FEAS").as_deref() {
        Ok("off") => (-1.0, 0),
        Ok(v) => {
            let (h, budget) = v.split_once(':').unwrap_or((v, "1000"));
            (
                h.parse().unwrap_or(f32::INFINITY),
                budget.parse().unwrap_or(1000),
            )
        }
        Err(_) => (f32::INFINITY, 1000),
    };
    let mut search = Search {
        ctx: &ctx,
        domain,
        problem,
        weight: config.weight,
        bind_policy: BindPolicy::from_env(),
        mac_budget: std::env::var("POTOROO_LFDR_MAC")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        trace: std::env::var("POTOROO_TRACE")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        defer: std::env::var("POTOROO_LFDR_DEFER").map_or(true, |v| v != "0"),
        keep_best: std::env::var("POTOROO_LFDR_DEFER").is_ok_and(|v| v == "best"),
        progress: std::env::var_os("POTOROO_LFDR_PROGRESS").is_some(),
        drop_stale: std::env::var("POTOROO_LFDR_STALE").map_or(true, |v| v != "0"),
        dead_new_threats: std::env::var("POTOROO_LFDR_NEWDEAD").map_or(true, |v| v != "0"),
        force_rounds: std::env::var("POTOROO_LFDR_FORCE")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(4),
        collapse: std::env::var("POTOROO_LFDR_COLLAPSE").is_ok_and(|v| v == "1"),
        feasibility_h: feas.0,
        feasibility_budget: feas.1,
        feasibility_at_pop: std::env::var("POTOROO_LFDR_FEASPOP").map_or(true, |v| v != "0"),
        audit: config.audit,
        optimal: config.weight == 1.0
            && lanes
                .iter()
                .all(|lane| lane.heuristic.admissible() && lane.weight.is_none_or(|w| w == 1.0)),
        shadow: None,
        tie_flaws: std::env::var("POTOROO_LFDR_TIE").is_ok_and(|v| v == "flaws"),
        zero_budget: std::env::var("POTOROO_LFDR_ZERO")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        zero_failfirst: std::env::var("POTOROO_LFDR_ZERO_FF").is_ok_and(|v| v == "1"),
        zero_adapt: std::env::var("POTOROO_LFDR_ZERO_ADAPT")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        nogood_budget: std::env::var("POTOROO_LFDR_NOGOOD")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        nogoods: Default::default(),
        learn: std::env::var("POTOROO_LFDR_LEARN")
            .is_ok_and(|v| v == "1" || v == "verify")
            .then(Default::default),
        learn_verify: std::env::var("POTOROO_LFDR_LEARN").is_ok_and(|v| v == "verify"),
        learn_dfs: Default::default(),
        learn_general: std::env::var("POTOROO_LFDR_LEARN_GENERAL")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        learn_time: Default::default(),
        min_cost: task
            .schemas
            .iter()
            .map(|schema| schema.cost)
            .min()
            .unwrap_or(0) as f32,
        pathmax: std::env::var("POTOROO_LFDR_PATHMAX").ok().map(|v| v != "0"),
        probe_budget: std::env::var("POTOROO_LFDR_PROBE")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        gen_bind: gen_bind_limit(),
        gen_check: std::env::var("POTOROO_LFDR_BINDFLAW").is_ok_and(|v| v.starts_with("genh")),
        proj: std::env::var("POTOROO_LFDR_PROJ")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .map(super::proj::Projection::new),
        noop: std::env::var("POTOROO_LFDR_NOOP").is_ok_and(|v| v == "1"),
        pref_boost: std::env::var("POTOROO_LFDR_PREF")
            .ok()
            .and_then(|v| v.parse().ok()),
        deficit: std::env::var("POTOROO_LFDR_DEFICIT")
            .is_ok_and(|v| v == "1")
            .then(|| super::proj::Deficit::new(&ctx)),
        visits: std::env::var("POTOROO_LFDR_VISITS")
            .is_ok_and(|v| v == "1" || v == "2")
            .then(|| super::visits::Visits::new(&ctx)),
        dump: std::env::var("POTOROO_LFDR_DUMP")
            .map(|v| v.split(',').filter_map(|n| n.parse().ok()).collect())
            .unwrap_or_default(),
        dead: None,
    };
    // Lifted lanes never ground: options that need the ground relaxed task
    // are refused rather than built for them.
    if let Some(lane) = lanes.iter().find(|lane| lane.heuristic.lifted()) {
        if let Some(option) = ground_option(config) {
            return Err(Unsupported(format!(
                "lane `{}`: {option} needs the ground relaxed task",
                lane.name
            )));
        }
    }
    // One planning graph serves every lane.
    let mut graph = None;
    // One lifted LM-cut serves every lifted lane.
    let mut lcut = None;
    // One ground relaxed task serves every cut-based lane. It is built
    // first: when it is too large to build, so is the planning graph, which
    // has no limit.
    let mut cuts = None;
    if let Some(lane) = lanes.iter().find(|lane| lane.heuristic.needs_cuts()) {
        let built = super::tlmcut::Cuts::new(&ctx)
            .map_err(|error| Unsupported(format!("lane `{}`: {error}", lane.name)))?;
        cuts = Some(Rc::new(built));
    }
    let mut running: Vec<Running> = Vec::with_capacity(lanes.len());
    for lane in lanes {
        let mut estimator = Estimator::new_shared(domain, problem, lane.heuristic, &mut graph);
        estimator
            .prepare(&ctx, &mut cuts, &mut lcut)
            .map_err(|error| Unsupported(format!("lane `{}`: {error}", lane.name)))?;
        running.push(Running {
            lane,
            estimator,
            queue: BinaryHeap::new(),
            exhausted: false,
            best_f: std::cell::Cell::new(f32::INFINITY),
            top_f: std::cell::Cell::new(f32::NEG_INFINITY),
            lazy_tried: std::cell::Cell::new(0),
            lazy_raised: std::cell::Cell::new(0),
            lazy_off: std::cell::Cell::new(false),
            zero_tried: std::cell::Cell::new(0),
            zero_unknown: std::cell::Cell::new(0),
            zero_off: std::cell::Cell::new(false),
            pref: BinaryHeap::new(),
            prio: [0, 0],
            pref_best_h: f32::INFINITY,
            pref_done: Default::default(),
        });
    }
    // Diagnostic (`POTOROO_ROOT_H=1`): plain LM-cut on the root plan.
    if std::env::var("POTOROO_ROOT_H").is_ok_and(|v| v == "1") {
        if let Some(cuts) = &cuts {
            eprintln!("root-h tlmcut-plain={}", cuts.lmcut(&ctx, &root));
        }
    }
    if let Audit::Shadow(kind) = config.audit {
        let mut estimator = Estimator::new_shared(domain, problem, kind, &mut graph);
        estimator
            .prepare(&ctx, &mut cuts, &mut lcut)
            .map_err(|error| Unsupported(format!("audit: {error}")))?;
        search.shadow = Some(estimator);
    }
    if let Some(mode) = config.dead_h2.or_else(super::dead::Mode::from_env) {
        let work = std::env::var("POTOROO_LFDR_DEADH2_WORK")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(2_000_000);
        let owned;
        let relaxed = match &cuts {
            Some(c) if c.relaxed().action_args.len() == c.relaxed().schema_of.len() => c.relaxed(),
            _ => {
                owned =
                    super::relaxed::Relaxed::build_with(&ctx, super::relaxed::GROUND_LIMIT, true)
                        .map_err(|error| Unsupported(format!("dead-plan test: {error}")))?;
                &owned
            }
        };
        let mut dead = super::dead::DeadH2::new(&ctx, relaxed, mode, work);
        if let Some(cap) = std::env::var("POTOROO_LFDR_DEADH2_CHOICE")
            .ok()
            .and_then(|v| v.parse().ok())
        {
            dead.choice_cap = cap;
        }
        search.dead = Some(dead);
    }
    stats.cost_optimal = search.optimal;
    for lane in &mut running {
        search.push(lane, root.clone(), &mut stats);
    }
    let start = Instant::now();
    struct PrintCounts;
    impl Drop for PrintCounts {
        fn drop(&mut self) {
            print_counts();
        }
    }
    let _print_counts = PrintCounts;
    loop {
        if running.iter().all(|l| l.exhausted) {
            search.learn_counts(&mut stats);
            return Ok((Outcome::NoSolution, stats));
        }
        for lane in &mut running {
            if lane.exhausted {
                continue;
            }
            if stats.generated >= config.node_limit
                || config
                    .time_limit
                    .is_some_and(|limit| start.elapsed() > limit)
            {
                search.learn_counts(&mut stats);
                if std::env::var_os("POTOROO_LFDR_MEMSTAT").is_some() {
                    memstat(&running);
                }
                return Ok((Outcome::LimitReached, stats));
            }
            if let Some(solution) = search.expand(lane, &mut stats) {
                stats.solved_by = Some(lane.lane.name.clone());
                search.learn_counts(&mut stats);
                return Ok((Outcome::Solved(solution), stats));
            }
        }
    }
}

/// The first option set that needs the ground relaxed task, which lifted
/// lanes ([`super::heuristic::Kind::lifted`]) never build.
fn ground_option(config: &Config) -> Option<&'static str> {
    if config.dead_h2.is_some()
        || std::env::var_os("POTOROO_LFDR_DEADH2").is_some_and(|v| !v.is_empty())
    {
        return Some("POTOROO_LFDR_DEADH2");
    }
    [
        "POTOROO_LFDR_SEQ",
        "POTOROO_LFDR_CAUSAL",
        "POTOROO_LFDR_CORE",
        "POTOROO_LFDR_LMCUT_FD",
        "POTOROO_LFDR_ALT",
        "POTOROO_LFDR_COVER",
    ]
    .into_iter()
    .find(|option| std::env::var(option).is_ok_and(|v| v == "1"))
}

/// Prints the heap the lanes' queues retain, by kind
/// (`POTOROO_LFDR_MEMSTAT=1`, when a limit is reached).
fn memstat(running: &[Running]) {
    let mut m = super::memstat::Mem::default();
    let (mut built, mut recipes, mut bases, mut recipe_bytes) = (0, 0, 0, 0);
    let mut plans = 0;
    let (mut threats, mut opens, mut steps, mut classes, mut unique) = (0, 0, 0, 0, 0);
    let mut count = |p: &Plan| {
        unique += 1;
        threats += p.num_threats;
        opens += p.num_opens;
        steps += p.num_steps();
        classes += p.bindings.num_classes();
    };
    // Recipes first, then built entries: what the built ones add.
    for pass in 0..2 {
        for lane in running {
            m.alloc(
                "queue",
                lane.queue.as_slice().as_ptr() as *const u8,
                lane.queue.capacity() * std::mem::size_of::<Node>(),
            );
            for node in lane.queue.iter() {
                match (&node.entry, pass) {
                    (Entry::Built(plan), 1) => {
                        plans += 1;
                        built += 1;
                        if m.rc("plan", plan) {
                            count(plan);
                            plan.walk(&mut m);
                        }
                    }
                    (Entry::Recipe { base, .. }, 0) => {
                        plans += 1;
                        recipes += 1;
                        if m.rc("expansion", base) {
                            bases += 1;
                            if m.rc("plan", &base.parent) {
                                count(&base.parent);
                                base.parent.walk(&mut m);
                            }
                            if let Some(w) = &base.witness {
                                w.walk(&mut m);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if pass == 0 {
            recipe_bytes = m.total();
        }
    }
    eprintln!(
        "memstat: {plans} queued ({built} built, {recipes} recipes over {bases} expansions); Node {} B, Plan {} B, Expansion {} B",
        std::mem::size_of::<Node>(),
        std::mem::size_of::<Plan>(),
        std::mem::size_of::<Expansion>()
    );
    eprintln!(
        "memstat: {unique} distinct plans, mean threats {:.1} opens {:.1} steps {:.1} classes {:.1}",
        threats as f64 / unique.max(1) as f64,
        opens as f64 / unique.max(1) as f64,
        steps as f64 / unique.max(1) as f64,
        classes as f64 / unique.max(1) as f64
    );
    eprintln!(
        "memstat: recipes retain {recipe_bytes} bytes, built entries add {}",
        m.total() - recipe_bytes
    );
    m.report("queue", plans);
}

/// A key for a plan's steps and their binding constraints, the same for
/// plans equal up to renaming steps and binding classes (sometimes
/// different for such plans: ties are broken by step index). It fixes
/// everything an unordered zero-step check reads: each step's schema; each
/// variable's object, or its class (labelled by first appearance) with its
/// domain; and the inequalities between classes.
fn index_links(plan: &Plan) -> usize {
    crate::chain::iter(&plan.links).count()
}

/// `POTOROO_LFDR_DUPDIAG=1`: count popped plans whose label-free key
/// (steps by schema and resolved arguments or domains; links and necessary
/// orderings between those step signatures; open count) repeats an earlier
/// pop. Equal keys are necessary for two plans to be the same up to step
/// renumbering, so distinct keys bound the distinct plans from below.
fn dup_diag() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var("POTOROO_LFDR_DUPDIAG").is_ok_and(|v| v == "1"))
}

thread_local! {
    /// (pops, distinct full keys, distinct step multisets) per f, and the key sets.
    #[allow(clippy::type_complexity)]
    static DUP: std::cell::RefCell<(
        std::collections::BTreeMap<i64, (usize, HashSet<u64>, HashSet<u64>)>,
        usize,
    )> = Default::default();
}

fn dup_diag_record(ctx: &Ctx, plan: &Plan, f: f32) {
    use super::binds::Resolved;
    use std::hash::{Hash, Hasher};
    let b = &plan.bindings;
    let n = plan.num_steps();
    let sig = |step: usize| -> Vec<u32> {
        if step == 0 || step > n {
            return vec![u32::MAX, step.min(n + 1) as u32];
        }
        let schema_index = b.steps()[step - 1] as usize;
        let schema = &ctx.task.schemas[schema_index];
        let mut sig = vec![schema_index as u32];
        for v in schema.var_base..schema.var_base + schema.var_count {
            match b.resolve(Term::Variable(crate::terms::Variable(v)), step) {
                Resolved::Object(o) => sig.extend([0, o.0]),
                Resolved::Class(k) => {
                    let domain = b.domain(k);
                    sig.extend([1, domain.len() as u32]);
                    sig.extend(domain.iter().map(|o| o.0));
                }
            }
        }
        sig
    };
    let sigs: Vec<Vec<u32>> = (1..=n).map(sig).collect();
    let mut steps = sigs.clone();
    steps.sort();
    let mut links: Vec<(Vec<u32>, Vec<u32>, u16)> = chain::iter(&plan.links)
        .map(|l| {
            let p = if (1..=n).contains(&l.producer()) {
                sigs[l.producer() - 1].clone()
            } else {
                sig(l.producer())
            };
            let c = if (1..=n).contains(&l.consumer()) {
                sigs[l.consumer() - 1].clone()
            } else {
                vec![u32::MAX - 1]
            };
            (p, c, l.cond)
        })
        .collect();
    links.sort();
    let mut orders: Vec<(&Vec<u32>, &Vec<u32>)> = Vec::new();
    for s in 1..=n {
        for p in 1..=n {
            if p != s
                && !plan
                    .orderings
                    .possibly_before(s, StepTime::AtEnd, p, StepTime::AtStart)
            {
                orders.push((&sigs[p - 1], &sigs[s - 1]));
            }
        }
    }
    orders.sort();
    let mut h1 = std::collections::hash_map::DefaultHasher::new();
    steps.hash(&mut h1);
    let multiset = h1.finish();
    links.hash(&mut h1);
    orders.hash(&mut h1);
    plan.num_opens.hash(&mut h1);
    let full = h1.finish();
    DUP.with(|d| {
        let mut d = d.borrow_mut();
        let e = d.0.entry(f as i64).or_default();
        e.0 += 1;
        e.1.insert(full);
        e.2.insert(multiset);
        d.1 += 1;
        if d.1 % 20_000 == 0 {
            for (f, (pops, full, multi)) in &d.0 {
                eprintln!(
                    "dupdiag f={f} pops={pops} distinct_keys={} distinct_multisets={}",
                    full.len(),
                    multi.len()
                );
            }
        }
    });
}

fn lifted_multiset(ctx: &Ctx, plan: &Plan) -> Vec<u32> {
    use super::binds::Resolved;
    const SEP: u32 = u32::MAX;
    let b = &plan.bindings;
    // Steps by a label-free signature.
    let mut order: Vec<(Vec<u32>, usize)> = (1..=plan.num_steps())
        .map(|step| {
            let schema_index = plan.bindings.steps()[step - 1] as usize;
            let schema = &ctx.task.schemas[schema_index];
            let mut sig = vec![schema_index as u32];
            for v in schema.var_base..schema.var_base + schema.var_count {
                match b.resolve(Term::Variable(crate::terms::Variable(v)), step) {
                    Resolved::Object(o) => sig.extend([0, o.0]),
                    Resolved::Class(k) => {
                        let domain = b.domain(k);
                        sig.extend([1, domain.len() as u32]);
                        sig.extend(domain.iter().map(|o| o.0));
                    }
                }
            }
            (sig, step)
        })
        .collect();
    order.sort_unstable();
    let mut label: crate::fasthash::FastMap<super::binds::ClassId, u32> = Default::default();
    let mut key = Vec::new();
    for (_, step) in &order {
        let schema_index = plan.bindings.steps()[step - 1] as usize;
        let schema = &ctx.task.schemas[schema_index];
        key.push(SEP);
        key.push(schema_index as u32);
        for v in schema.var_base..schema.var_base + schema.var_count {
            match b.resolve(Term::Variable(crate::terms::Variable(v)), *step) {
                Resolved::Object(o) => key.extend([0, o.0]),
                Resolved::Class(k) => {
                    let k = b.representative(k);
                    let next = label.len() as u32;
                    let l = *label.entry(k).or_insert(next);
                    key.extend([1, l]);
                }
            }
        }
    }
    // Domains by label.
    let mut labelled: Vec<(u32, super::binds::ClassId)> =
        label.iter().map(|(&k, &l)| (l, k)).collect();
    labelled.sort_unstable();
    for &(_, k) in &labelled {
        key.push(SEP);
        key.extend(b.domain(k).iter().map(|o| o.0));
    }
    // Inequalities between labelled classes, or with a bound class's object.
    let mut distinct: Vec<(u32, u32, u32)> = Vec::new();
    for c in 0..b.num_classes() as super::binds::ClassId {
        let r = b.representative(c);
        let Some(&l) = label.get(&r) else { continue };
        for &d in b.distinct(c) {
            let rd = b.representative(d);
            if let Some(&m) = label.get(&rd) {
                distinct.push((0, l.min(m), l.max(m)));
            } else if let Some(o) = b.value(rd) {
                distinct.push((1, l, o.0));
            }
        }
    }
    distinct.sort_unstable();
    distinct.dedup();
    key.push(SEP);
    for (kind, x, y) in distinct {
        key.extend([kind, x, y]);
    }
    key
}

/// A plan's steps as a sorted multiset: per step its schema and, per
/// schema variable, the object or the domain it is bound to.
fn step_multiset(ctx: &Ctx, plan: &Plan) -> Vec<u32> {
    use super::binds::Resolved;
    let mut steps: Vec<Vec<u32>> = (1..=plan.num_steps())
        .map(|step| {
            let schema_index = plan.bindings.steps()[step - 1] as usize;
            let schema = &ctx.task.schemas[schema_index];
            let mut key = vec![schema_index as u32];
            for v in schema.var_base..schema.var_base + schema.var_count {
                match plan
                    .bindings
                    .resolve(Term::Variable(crate::terms::Variable(v)), step)
                {
                    Resolved::Object(o) => key.extend([0, o.0]),
                    Resolved::Class(k) => {
                        let domain = plan.bindings.domain(k);
                        key.extend([1, domain.len() as u32]);
                        key.extend(domain.iter().map(|o| o.0));
                    }
                }
            }
            key
        })
        .collect();
    steps.sort_unstable();
    let mut out = Vec::new();
    for s in steps {
        out.push(u32::MAX);
        out.extend(s);
    }
    out
}

/// Most forced refinements one expansion applies in place.
const COLLAPSE_LIMIT: usize = 256;

/// The refinements of the selected flaw, or of the chosen binding.
fn refine_selected(
    ctx: &Ctx,
    plan: &Plan,
    selected: &super::flaws::Flaw,
    binding: &Option<(super::binds::ClassId, Vec<Object>)>,
) -> (Refined, Vec<(super::plan::Choice, Plan)>) {
    match binding {
        Some((class, objects)) => (
            Refined::Bind(*class),
            super::plan::refine_bind(ctx, plan, *class, objects),
        ),
        None => match selected {
            super::flaws::Flaw::Threat(t) => {
                (Refined::Threat(*t), refine_threat(ctx, plan, *t, None))
            }
            super::flaws::Flaw::Open(o) => (Refined::Open(*o), refine_open(ctx, plan, *o, None)),
            super::flaws::Flaw::Dead => (Refined::Bind(0), Vec::new()),
        },
    }
}

/// Rebuilds the child that `choice` names from `parent`.
fn rebuild(ctx: &Ctx, parent: &Plan, flaw: Refined, choice: super::plan::Choice) -> Option<Plan> {
    let mut children = match (flaw, choice) {
        (Refined::Open(o), _) => refine_open(ctx, parent, o, Some(choice)),
        (Refined::Threat(t), _) => refine_threat(ctx, parent, t, Some(choice)),
        (Refined::Bind(class), super::plan::Choice::Bind(o)) => {
            super::plan::refine_bind(ctx, parent, class, &[o])
        }
        (Refined::Bind(_), _) => Vec::new(),
    };
    debug_assert!(children.len() <= 1);
    children.pop().map(|(_, plan)| plan)
}

/// When an unbound variable is the flaw to refine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindPolicy {
    /// Never: variables are ground only at completion.
    Never,
    /// Once no open condition remains, before separable threats.
    End,
    /// As `End`, restricted to classes in the remaining threats.
    Threat,
    /// Whenever its domain is smaller than the selected flaw's repairs.
    Lr,
    /// Before any flaw, whenever some class's (symmetry-reduced) domain has
    /// at most this many objects; otherwise as `Threat`
    /// (`POTOROO_LFDR_BINDFLAW=eager[:K]`, K default 8). A committed step
    /// with an unbound class makes every instance free in the cut
    /// relaxation, so splitting small classes at once restores the ground
    /// bound (airport: one airplane parameter per schema).
    Eager(usize),
}

impl BindPolicy {
    fn from_env() -> Self {
        match std::env::var("POTOROO_LFDR_BINDFLAW").as_deref() {
            Ok("never") => BindPolicy::Never,
            Ok("end") => BindPolicy::End,
            Ok("lr") => BindPolicy::Lr,
            Ok(v) if v == "eager" || v.starts_with("eager:") => BindPolicy::Eager(
                v.strip_prefix("eager:")
                    .and_then(|k| k.parse().ok())
                    .unwrap_or(8),
            ),
            // Generation splits small classes (`gen_bind_limit`); any left
            // over (past the split cap) are bound eagerly at pop.
            Ok(v) if v == "gen" || v.starts_with("gen:") => BindPolicy::Eager(gen_bind_limit()),
            _ => BindPolicy::Threat,
        }
    }
}

/// `POTOROO_LFDR_BINDFLAW=gen[:K]`: split every generated child on its
/// classes with at most K (default 8) symmetry-reduced objects before
/// ranking, so no child is ranked with every grounding of a small class free
/// in the cut relaxation; 0 when off.
fn gen_bind_limit() -> usize {
    match std::env::var("POTOROO_LFDR_BINDFLAW").as_deref() {
        Ok(v) if v == "gen" || v.starts_with("gen:") => v
            .strip_prefix("gen:")
            .and_then(|k| k.parse().ok())
            .unwrap_or(8),
        Ok(v) if v == "genh" || v.starts_with("genh:") => v
            .strip_prefix("genh:")
            .and_then(|k| k.parse().ok())
            .unwrap_or(8),
        _ => 0,
    }
}

fn choose_binding(
    ctx: &Ctx,
    plan: &Plan,
    selected: &super::flaws::Flaw,
    policy: BindPolicy,
    degree_binding: bool,
) -> Option<(super::binds::ClassId, Vec<Object>)> {
    use super::flaws::Flaw;
    match policy {
        BindPolicy::Never => None,
        BindPolicy::End => {
            if plan.num_opens > 0 || matches!(selected, Flaw::Dead) {
                return None;
            }
            if let Flaw::Threat(t) = selected {
                if super::plan::definite(ctx, plan, t) {
                    return None;
                }
            }
            super::plan::binding_candidates(ctx, plan)
                .into_iter()
                .next()
                .map(|(c, _, d)| (c, d))
        }
        BindPolicy::Threat => threat_binding(ctx, plan, selected, degree_binding),
        BindPolicy::Lr => {
            let (class, _, objects) = super::plan::binding_candidates(ctx, plan)
                .into_iter()
                .next()?;
            let repairs = match selected {
                Flaw::Dead => return None,
                Flaw::Threat(t) => super::plan::count_threat_options(ctx, plan, t).unwrap_or(0),
                Flaw::Open(o) => super::plan::count_refinements(ctx, plan, *o, objects.len() + 1),
            };
            (objects.len() < repairs).then_some((class, objects))
        }
        BindPolicy::Eager(limit) => {
            if matches!(selected, Flaw::Dead) {
                return None;
            }
            match super::plan::binding_candidates(ctx, plan)
                .into_iter()
                .next()
            {
                Some((class, _, objects)) if objects.len() <= limit => Some((class, objects)),
                _ => threat_binding(ctx, plan, selected, degree_binding),
            }
        }
    }
}

/// Bindings chosen to force threats (dom/deg with forward checking). Over
/// the classes in separable threats: prune objects that leave some threat
/// without a repair; an empty domain kills the plan and a single survivor is
/// a forced binding taken at once. Otherwise, once no open condition remains
/// or the surviving domain undercuts the selected flaw's repairs, bind the
/// class minimising domain size over threat degree, trying first the objects
/// that remove the most threats.
fn threat_binding(
    ctx: &Ctx,
    plan: &Plan,
    selected: &super::flaws::Flaw,
    degree_rule: bool,
) -> Option<(super::binds::ClassId, Vec<Object>)> {
    use super::flaws::Flaw;
    if matches!(selected, Flaw::Dead) || plan.num_threats == 0 {
        return None;
    }
    if let Flaw::Threat(t) = selected {
        if super::plan::definite(ctx, plan, t) {
            return None;
        }
    }
    let mut touching: std::collections::HashMap<super::binds::ClassId, Vec<super::plan::Threat>> =
        Default::default();
    for t in chain::iter(&plan.threats) {
        if super::plan::definite(ctx, plan, t) {
            continue;
        }
        let mut classes = super::plan::threat_classes(ctx, plan, t);
        classes.sort();
        classes.dedup();
        for c in classes {
            touching.entry(c).or_default().push(*t);
        }
    }
    if touching.is_empty() {
        return None;
    }
    let mut best: Option<(f32, usize, super::binds::ClassId, Vec<Object>)> = None;
    for (class, full, domain) in super::plan::binding_candidates(ctx, plan) {
        let Some(threats) = touching.get(&class) else {
            continue;
        };
        if domain.len() > 16 {
            continue;
        }
        let mut viable = super::plan::viable_values(ctx, plan, class, &domain, threats);
        // Symmetric objects stand or fall together, so no viable
        // representative means none at all. One representative is forced only
        // when symmetry did not remove its alternatives.
        let forced = viable.len() == 1
            && (full.len() == domain.len()
                || super::plan::viable_values(ctx, plan, class, &full, threats).len() == 1);
        if viable.is_empty() || forced {
            let objects = viable.into_iter().map(|(o, _)| o).collect();
            return Some((class, objects));
        }
        // Decide on the unreduced size: symmetry shrinks a binding's
        // children, not its commitment (pruned objects stay possible for
        // other classes), so it must not make binding look cheaper.
        let size = viable.len() + (full.len() - domain.len());
        if size <= 1 {
            continue;
        }
        viable.sort_by_key(|(o, removed)| (std::cmp::Reverse(*removed), *o));
        let score = size as f32 / threats.len() as f32;
        if best.as_ref().is_none_or(|(s, _, _, _)| score < *s) {
            best = Some((
                score,
                size,
                class,
                viable.into_iter().map(|(o, _)| o).collect(),
            ));
        }
    }
    let (score, size, class, objects) = best?;
    // A class whose surviving domain is no larger than the number of
    // separable threats it touches settles at least as many threats as it
    // creates children: bind it whatever the selected flaw.
    if plan.num_opens == 0 || (degree_rule && score <= 1.0) {
        return Some((class, objects));
    }
    let repairs = match selected {
        Flaw::Threat(t) => super::plan::count_threat_options(ctx, plan, t).unwrap_or(0),
        Flaw::Open(o) => super::plan::count_refinements(ctx, plan, *o, size + 1),
        Flaw::Dead => return None,
    };
    (size < repairs).then_some((class, objects))
}

/// Grounds every step variable consistently with bindings and static
/// constraints, linearises, and validates against the STRIPS semantics.
pub(crate) fn complete(
    ctx: &Ctx,
    domain: &Domain,
    problem: &Problem,
    plan: &Plan,
) -> Option<Solution> {
    let mut bindings = plan.bindings.clone();
    let mut budget = usize::MAX;
    if ground_within(ctx, plan, &mut bindings, &mut budget) != Some(true) {
        if std::env::var_os("POTOROO_TRACE").is_some() {
            eprintln!("  (grounding search exhausted)");
        }
        return None;
    }
    // Topological order from the transitive orderings.
    let n = plan.num_steps();
    let mut placed = vec![false; n + 1];
    let mut order = Vec::with_capacity(n);
    while order.len() < n {
        let next = (1..=n).find(|&s| {
            !placed[s]
                && (1..=n).all(|p| {
                    placed[p]
                        || p == s
                        || plan
                            .orderings
                            .possibly_before(s, StepTime::AtEnd, p, StepTime::AtStart)
                })
        });
        let Some(next) = next else {
            if std::env::var_os("POTOROO_TRACE").is_some() {
                eprintln!("  (no topological order)");
            }
            return None;
        };
        placed[next] = true;
        order.push(next);
    }
    let mut actions = Vec::with_capacity(n);
    for step in order {
        let schema = ctx.schema_of(plan, step);
        let args: Vec<Object> = schema
            .parameters
            .iter()
            .map(|v| bindings.binding(Term::Variable(*v), step).as_object())
            .collect();
        actions.push((schema.action, args));
    }
    let solution = Solution {
        actions,
        cost: plan.cost,
    };
    match validate(domain, problem, &solution) {
        Ok(()) => Some(solution),
        Err(e) => panic!(
            "lifted FDR produced an invalid plan: {e}\n{}",
            solution.format(domain, problem)
        ),
    }
}

/// Depth-first grounding of the unbound classes, smallest domain first,
/// with arc consistency at each assignment (MAC). `None` when the assignment
/// budget runs out before an answer.
fn ground_within(
    ctx: &Ctx,
    plan: &Plan,
    bindings: &mut super::binds::LBindings,
    budget: &mut usize,
) -> Option<bool> {
    let Some(class) = bindings
        .unbound_classes()
        .min_by_key(|&c| (bindings.domain(c).len(), c))
    else {
        return Some(true);
    };
    let objects: Vec<Object> = bindings.domain(class).iter().collect();
    for o in objects {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        let Some(next) = bindings.bind(class, o) else {
            continue;
        };
        let mut probe = plan.clone();
        probe.bindings = next;
        let Some(mut propagated) = super::plan::propagate_statics(ctx, &probe) else {
            continue;
        };
        match ground_within(ctx, plan, &mut propagated, budget) {
            Some(true) => {
                *bindings = propagated;
                return Some(true);
            }
            None => return None,
            Some(false) => {}
        }
    }
    Some(false)
}

/// A solution of the plan's binding constraints within `budget` assignments,
/// trying `hint` (a solution for the parent) first: its values are bound at
/// once and checked by one propagation, and only the classes it does not
/// settle are searched.
pub fn find_witness(ctx: &Ctx, plan: &Plan, hint: Option<&Witness>, budget: usize) -> Feasibility {
    let extract = |b: &super::binds::LBindings| -> Feasibility {
        let mut w = Witness::default();
        for c in plan.bindings.unbound_classes() {
            w.set(c, b.value(c));
        }
        Feasibility::Witness(w)
    };
    // The parent's solution, repaired where this plan departs from it; then
    // a fresh search by table lookups; then search with propagation, which
    // can prove infeasibility within the budget.
    if let Some(hint) = hint {
        if let Some(w) = super::plan::extend_witness(ctx, plan, hint, 256) {
            return Feasibility::Witness(w);
        }
    }
    if let Some(w) = super::plan::extend_witness(ctx, plan, &Witness::default(), 2048) {
        return Feasibility::Witness(w);
    }
    let mut bindings = plan.bindings.clone();
    let mut budget = budget;
    match ground_within(ctx, plan, &mut bindings, &mut budget) {
        Some(true) => extract(&bindings),
        Some(false) => Feasibility::Infeasible,
        None => Feasibility::Unknown,
    }
}

/// Whether the plan's binding constraints have a solution, searched within
/// `budget` assignments; an exhausted budget counts as feasible.
pub fn bindings_feasible(ctx: &Ctx, plan: &Plan, budget: usize) -> bool {
    let mut bindings = plan.bindings.clone();
    let mut budget = budget;
    ground_within(ctx, plan, &mut bindings, &mut budget) != Some(false)
}

/// Simulates the plan under STRIPS semantics (deletes before adds).
pub fn validate(domain: &Domain, problem: &Problem, solution: &Solution) -> Result<(), String> {
    let mut state: HashSet<Atom> = problem.init_atoms.clone();
    for (time, (action, args)) in solution.actions.iter().enumerate() {
        let schema = &domain.actions[*action];
        let mut s: Vec<Option<Object>> = vec![None; schema.var_types.len()];
        for (v, o) in schema.parameters.iter().zip(args) {
            s[v.0 as usize] = Some(*o);
        }
        if !holds(&schema.precondition, &s, &state) {
            return Err(format!("step {time} ({}) is not applicable", schema.name));
        }
        let mut next = state.clone();
        for e in &schema.effects {
            if let Literal::Negation(a) = &e.literal {
                next.remove(&ground_atom(a, &s));
            }
        }
        for e in &schema.effects {
            if let Literal::Atom(a) = &e.literal {
                next.insert(ground_atom(a, &s));
            }
        }
        state = next;
    }
    if holds(&problem.goal, &[], &state) {
        Ok(())
    } else {
        Err("goal not reached".into())
    }
}

/// Whether a plan can be completed without adding a step.
pub enum ZeroStep {
    /// A linearisation of the committed steps, each used once, that solves
    /// the task: a solution costing what the plan costs.
    Found(Solution),
    /// No grounding satisfying the bindings and no linearisation respecting
    /// the orderings and causal links is a solution, so every solution the
    /// search can reach from the plan adds a step. (Refinements keep every
    /// causal link unthreatened, so reachable solutions respect them; this is
    /// all the optimality argument, Theorem 2 of `docs/lifted-fdr-tlmcut.md`,
    /// asks of a plan's f.)
    None,
    /// The budget ran out.
    Unknown,
}

/// Searches the completions of `plan` that add no step: forward depth-first
/// search over the committed steps, each applied once when every step that
/// must precede it has been, binding its unbound classes to objects of their
/// domains (with static propagation) as it is applied. Applicability and
/// effects are the STRIPS semantics [`validate`] checks. States are memoised
/// by their full key (steps done, atoms, class values), so a pruned state is
/// one already shown to lead nowhere. `budget` counts step applications.
pub fn zero_step_completion(
    ctx: &Ctx,
    domain: &Domain,
    problem: &Problem,
    plan: &Plan,
    budget: usize,
) -> ZeroStep {
    zero_step_sequence(ctx, domain, problem, plan, budget, false)
}

/// As [`zero_step_completion`]; with `unordered`, the plan's orderings and
/// causal links are ignored: is there any order of exactly its steps, under
/// its bindings, that reaches the goal? A plan with the same steps and
/// bindings has a zero-step completion only if there is.
pub fn zero_step_sequence(
    ctx: &Ctx,
    domain: &Domain,
    problem: &Problem,
    plan: &Plan,
    budget: usize,
    unordered: bool,
) -> ZeroStep {
    #[allow(clippy::type_complexity)]
    struct Dfs<'a, 'c> {
        ctx: &'c Ctx<'a>,
        domain: &'a Domain,
        problem: &'a Problem,
        plan: &'c Plan,
        budget: usize,
        /// Applicability tests, applicable or not: 64 per budgeted state.
        attempts: usize,
        seen: HashSet<(Vec<bool>, Vec<Atom>, Vec<Option<Object>>)>,
        order: Vec<usize>,
        /// Causal links: producer, consumer, and the protected condition as
        /// an atom over the consumer's variables (`None` for a `none` value,
        /// which is not checked).
        links: Vec<(usize, usize, Option<Atom>)>,
        /// Whether a step that is safe to apply is applied at once, without
        /// branching: no schema has a negative precondition.
        eager: bool,
        /// Orderings ignored (and no links): any order of the steps.
        unordered: bool,
    }
    /// Positive atoms of a precondition formula (conjunctions only; anything
    /// else yields `None`, which disables eager application).
    fn positive_atoms<'f>(f: &'f Formula, out: &mut Vec<&'f Atom>) -> bool {
        match f {
            Formula::True => true,
            Formula::Atom(a) => {
                out.push(a);
                true
            }
            Formula::Equality { .. } | Formula::Inequality { .. } => true,
            Formula::Conjunction(fs) => fs.iter().all(|f| positive_atoms(f, out)),
            _ => false,
        }
    }
    impl Dfs<'_, '_> {
        /// `Some(true)`: found (in `order`, with `found` bindings);
        /// `Some(false)`: none below; `None`: out of budget.
        fn run(
            &mut self,
            state: &HashSet<Atom>,
            done: &mut Vec<bool>,
            bindings: &super::binds::LBindings,
            found: &mut Option<super::binds::LBindings>,
        ) -> Option<bool> {
            let n = self.plan.num_steps();
            if self.order.len() == n {
                if holds(&self.problem.goal, &[], state) {
                    *found = Some(bindings.clone());
                    return Some(true);
                }
                return Some(false);
            }
            let key = {
                let mut atoms: Vec<Atom> = state.iter().cloned().collect();
                atoms
                    .sort_unstable_by(|l, r| (l.predicate, &l.terms).cmp(&(r.predicate, &r.terms)));
                let values = (0..bindings.num_classes())
                    .map(|c| bindings.value(c as super::binds::ClassId))
                    .collect();
                (done.clone(), atoms, values)
            };
            if !self.seen.insert(key) {
                return Some(false);
            }
            if self.eager {
                if let Some(step) = self.safe_step(state, done, bindings) {
                    // A safe step can move to the front of any solution below,
                    // so it is the only choice here.
                    return self.bind_and_apply(step, &[], 0, state, done, bindings, found);
                }
            }
            let mut exhausted = false;
            for step in 1..=n {
                if done[step] {
                    continue;
                }
                let ready = self.unordered
                    || (1..=n).all(|p| {
                        done[p]
                            || p == step
                            || self.plan.orderings.possibly_before(
                                step,
                                StepTime::AtEnd,
                                p,
                                StepTime::AtStart,
                            )
                    });
                if !ready {
                    continue;
                }
                let schema = self.ctx.schema_of(self.plan, step);
                let mut classes: Vec<super::binds::ClassId> = Vec::new();
                for v in &schema.parameters {
                    let c = bindings.representative(bindings.class(*v, step));
                    if bindings.value(c).is_none() && !classes.contains(&c) {
                        classes.push(c);
                    }
                }
                match self.bind_and_apply(step, &classes, 0, state, done, bindings, found) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => exhausted = true,
                }
            }
            if exhausted {
                None
            } else {
                Some(false)
            }
        }

        /// A ready, fully bound step `s`, applicable in `state`, such that no
        /// remaining step that may precede it needs one of its deletes or
        /// deletes one of its adds. Take a solution of the remaining steps
        /// and move `s` to the front. The steps `P` that came before it may
        /// precede it, so they still find their preconditions: `s`'s deletes
        /// are none of them, its adds survive `P`, and an extra fact falsifies
        /// no precondition (none is negative). After `P` and `s`, the state
        /// contains the original one (a fact `P` added and `s` deleted is now
        /// kept), so the rest of the solution still applies. Orderings hold
        /// since `s` is ready; causal links are rechecked as steps are applied.
        fn safe_step(
            &self,
            state: &HashSet<Atom>,
            done: &[bool],
            bindings: &super::binds::LBindings,
        ) -> Option<usize> {
            let n = self.plan.num_steps();
            let value = |v: crate::terms::Variable, step: usize| {
                bindings.value(bindings.representative(bindings.class(v, step)))
            };
            let ground = |step: usize| -> Option<Vec<Option<Object>>> {
                let schema = self.ctx.schema_of(self.plan, step);
                let action = &self.domain.actions[schema.action];
                let mut s = vec![None; action.var_types.len()];
                for (i, v) in schema.parameters.iter().enumerate() {
                    s[action.parameters[i].0 as usize] = Some(value(*v, step)?);
                }
                Some(s)
            };
            let may_precede = |r: usize, s: usize| {
                self.unordered
                    || self
                        .plan
                        .orderings
                        .possibly_before(r, StepTime::AtEnd, s, StepTime::AtStart)
            };
            // Could an atom of the precondition of a remaining step that may
            // precede `except` equal `d`?
            let needed = |d: &Atom, except: usize| -> bool {
                #[allow(clippy::needless_range_loop)]
                for r in 1..=n {
                    if done[r] || r == except || !may_precede(r, except) {
                        continue;
                    }
                    let schema = self.ctx.schema_of(self.plan, r);
                    let action = &self.domain.actions[schema.action];
                    let mut atoms = Vec::new();
                    positive_atoms(&action.precondition, &mut atoms);
                    let resolve = |t: Term| -> Option<Object> {
                        match t {
                            Term::Object(o) => Some(o),
                            Term::Variable(v) => {
                                let i = action.parameters.iter().position(|p| *p == v)?;
                                value(schema.parameters[i], r)
                            }
                        }
                    };
                    for a in atoms {
                        if a.predicate == d.predicate
                            && a.terms
                                .iter()
                                .zip(&d.terms)
                                .all(|(t, u)| match (resolve(*t), u) {
                                    (Some(o), Term::Object(p)) => o == *p,
                                    _ => true,
                                })
                        {
                            return true;
                        }
                    }
                }
                false
            };
            // Could a delete of a remaining step that may precede `except`
            // equal `a`?
            let deletable = |a: &Atom, except: usize| -> bool {
                (1..=n).any(|r| {
                    if done[r] || r == except || !may_precede(r, except) {
                        return false;
                    }
                    let schema = self.ctx.schema_of(self.plan, r);
                    let action = &self.domain.actions[schema.action];
                    let resolve = |t: Term| -> Option<Object> {
                        match t {
                            Term::Object(o) => Some(o),
                            Term::Variable(v) => {
                                let i = action.parameters.iter().position(|p| *p == v)?;
                                value(schema.parameters[i], r)
                            }
                        }
                    };
                    action.effects.iter().any(|e| match &e.literal {
                        Literal::Negation(d) => {
                            d.predicate == a.predicate
                                && d.terms.iter().zip(&a.terms).all(|(t, u)| {
                                    match (resolve(*t), u) {
                                        (Some(o), Term::Object(p)) => o == *p,
                                        _ => true,
                                    }
                                })
                        }
                        _ => false,
                    })
                })
            };
            'steps: for step in 1..=n {
                if done[step] {
                    continue;
                }
                let ready = self.unordered
                    || (1..=n).all(|p| {
                        done[p]
                            || p == step
                            || self.plan.orderings.possibly_before(
                                step,
                                StepTime::AtEnd,
                                p,
                                StepTime::AtStart,
                            )
                    });
                if !ready {
                    continue;
                }
                let Some(s) = ground(step) else { continue };
                let action = &self.domain.actions[self.ctx.schema_of(self.plan, step).action];
                if !holds(&action.precondition, &s, state) {
                    continue;
                }
                for e in &action.effects {
                    if let Literal::Negation(a) = &e.literal {
                        let d = ground_atom(a, &s);
                        if state.contains(&d) && needed(&d, step) {
                            continue 'steps;
                        }
                    }
                }
                for e in &action.effects {
                    if let Literal::Atom(a) = &e.literal {
                        if deletable(&ground_atom(a, &s), step) {
                            continue 'steps;
                        }
                    }
                }
                return Some(step);
            }
            None
        }

        #[allow(clippy::too_many_arguments)]
        fn bind_and_apply(
            &mut self,
            step: usize,
            classes: &[super::binds::ClassId],
            next: usize,
            state: &HashSet<Atom>,
            done: &mut Vec<bool>,
            bindings: &super::binds::LBindings,
            found: &mut Option<super::binds::LBindings>,
        ) -> Option<bool> {
            if let Some(&class) = classes.get(next) {
                if bindings.value(class).is_some() {
                    return self.bind_and_apply(
                        step,
                        classes,
                        next + 1,
                        state,
                        done,
                        bindings,
                        found,
                    );
                }
                let objects: Vec<Object> = bindings.domain(class).iter().collect();
                let mut exhausted = false;
                for o in objects {
                    let Some(bound) = bindings.bind(class, o) else {
                        continue;
                    };
                    let mut probe = self.plan.clone();
                    probe.bindings = bound;
                    let Some(propagated) = super::plan::propagate_statics(self.ctx, &probe) else {
                        continue;
                    };
                    match self.bind_and_apply(
                        step,
                        classes,
                        next + 1,
                        state,
                        done,
                        &propagated,
                        found,
                    ) {
                        Some(true) => return Some(true),
                        Some(false) => {}
                        None => exhausted = true,
                    }
                }
                return if exhausted { None } else { Some(false) };
            }
            if self.budget == 0 || self.attempts == 0 {
                return None;
            }
            self.attempts -= 1;
            let schema = self.ctx.schema_of(self.plan, step);
            let action = &self.domain.actions[schema.action];
            let mut s: Vec<Option<Object>> = vec![None; action.var_types.len()];
            for (i, v) in schema.parameters.iter().enumerate() {
                let Some(o) = bindings.value(bindings.representative(bindings.class(*v, step)))
                else {
                    return Some(false);
                };
                s[action.parameters[i].0 as usize] = Some(o);
            }
            if !holds(&action.precondition, &s, state) {
                return Some(false);
            }
            self.budget -= 1;
            let mut after = state.clone();
            for e in &action.effects {
                if let Literal::Negation(a) = &e.literal {
                    after.remove(&ground_atom(a, &s));
                }
            }
            for e in &action.effects {
                if let Literal::Atom(a) = &e.literal {
                    after.insert(ground_atom(a, &s));
                }
            }
            // An active link (producer applied, consumer not yet) must keep
            // its condition: a step in between that clobbers it would leave
            // a threat no refinement can.
            for (producer, consumer, atom) in &self.links {
                let open =
                    *producer == super::plan::INIT_ID || *producer == step || done[*producer];
                let pending =
                    *consumer == super::plan::GOAL_ID || (*consumer != step && !done[*consumer]);
                let Some(atom) = atom else { continue };
                if !(open && pending) {
                    continue;
                }
                let mut terms = Vec::with_capacity(atom.terms.len());
                for t in &atom.terms {
                    match t {
                        Term::Object(o) => terms.push(Term::Object(*o)),
                        Term::Variable(v) => match bindings
                            .value(bindings.representative(bindings.class(*v, *consumer)))
                        {
                            Some(o) => terms.push(Term::Object(o)),
                            None => break,
                        },
                    }
                }
                if terms.len() == atom.terms.len()
                    && !after.contains(&Atom {
                        predicate: atom.predicate,
                        terms,
                    })
                {
                    return Some(false);
                }
            }
            done[step] = true;
            self.order.push(step);
            let result = self.run(&after, done, bindings, found);
            if result != Some(true) {
                self.order.pop();
                done[step] = false;
            }
            result
        }
    }

    let mut dfs = Dfs {
        ctx,
        domain,
        problem,
        plan,
        budget,
        attempts: budget.saturating_mul(64),
        seen: HashSet::new(),
        order: Vec::new(),
        links: if unordered {
            Vec::new()
        } else {
            chain::iter(&plan.links)
                .map(|link| {
                    let fact = ctx.condition(plan, link.consumer(), link.cond);
                    (link.producer(), link.consumer(), ctx.task.atom_of(fact))
                })
                .collect()
        },
        unordered,
        eager: domain.actions.iter().all(|action| {
            let mut atoms = Vec::new();
            positive_atoms(&action.precondition, &mut atoms)
        }) && {
            let mut atoms = Vec::new();
            positive_atoms(&problem.goal, &mut atoms)
        } && std::env::var("POTOROO_LFDR_ZERO_EAGER").map_or(true, |v| v != "0"),
    };
    let mut done = vec![false; plan.num_steps() + 1];
    let mut found = None;
    match dfs.run(&problem.init_atoms, &mut done, &plan.bindings, &mut found) {
        Some(true) => {
            let bindings = found.expect("a found completion has bindings");
            let actions = dfs
                .order
                .iter()
                .map(|&step| {
                    let schema = ctx.schema_of(plan, step);
                    let args = schema
                        .parameters
                        .iter()
                        .map(|v| {
                            bindings
                                .value(bindings.representative(bindings.class(*v, step)))
                                .expect("bound")
                        })
                        .collect();
                    (schema.action, args)
                })
                .collect();
            let solution = Solution {
                actions,
                cost: plan.cost,
            };
            match validate(domain, problem, &solution) {
                Ok(()) => ZeroStep::Found(solution),
                Err(e) => panic!(
                    "zero-step completion is invalid: {e}\n{}",
                    solution.format(domain, problem)
                ),
            }
        }
        Some(false) => ZeroStep::None,
        None => ZeroStep::Unknown,
    }
}

fn subst(t: Term, s: &[Option<Object>]) -> Object {
    match t {
        Term::Object(o) => o,
        Term::Variable(v) => s[v.0 as usize].expect("bound parameter"),
    }
}

fn ground_atom(a: &Atom, s: &[Option<Object>]) -> Atom {
    Atom {
        predicate: a.predicate,
        terms: a.terms.iter().map(|t| Term::Object(subst(*t, s))).collect(),
    }
}

fn holds(f: &Formula, s: &[Option<Object>], state: &HashSet<Atom>) -> bool {
    match f {
        Formula::True => true,
        Formula::False => false,
        Formula::Atom(a) => state.contains(&ground_atom(a, s)),
        Formula::Negation(a) => !state.contains(&ground_atom(a, s)),
        Formula::Equality { left, right, .. } => subst(*left, s) == subst(*right, s),
        Formula::Inequality { left, right, .. } => subst(*left, s) != subst(*right, s),
        Formula::Conjunction(fs) => fs.iter().all(|f| holds(f, s, state)),
        Formula::Disjunction(fs) => fs.iter().any(|f| holds(f, s, state)),
        Formula::Exists { .. } | Formula::Forall { .. } => panic!("quantifier in a supported task"),
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn queue_entries_stay_small() {
        // A queued child is a recipe: ranks, id, shared expansion, choice.
        assert!(
            std::mem::size_of::<super::Node>() <= 40,
            "{}",
            std::mem::size_of::<super::Node>()
        );
    }
}
