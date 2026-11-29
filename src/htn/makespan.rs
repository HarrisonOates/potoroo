//! POCL makespan search with unit or explicit frontend durations. AND nodes retain method orderings;
//! OR nodes choose a minimum critical path. Validity uses causal links and
//! delete-threat protection, not Graphplan-style action interference.
//! Unit durations are the default; explicit provenance gives auxiliary steps zero duration.
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::model::{Problem, TaskId};
use super::modification::ModificationTdg;
use super::plan::{Link, Occurrence, Plan};
use super::refine::{self, FlawSelection, Refinement};
use super::search::{AStarTieBreak, Config, Outcome, SearchResult, Solution, Stats, StopReason};
use super::tdg::{Tdg, TdgMode, COST_CAP};
use super::unit_cycles::{UnitCyclePolicy, UnitCyclePruner};
use super::validate::{self, Certificate};
use crate::plan::{GOAL_ID, INIT_ID};

// Opt-in coarse timing avoids requiring privileged sampling on restricted hosts.
// Disabled measurements execute their closure directly; no per-node clocks.
struct Profile {
    enabled: bool,
    started: Instant,
    elapsed: [Duration; 5],
    calls: [usize; 5],
    reused: usize,
}
impl Profile {
    fn new() -> Self {
        Self {
            enabled: std::env::var_os("POTOROO_HTN_PROFILE").is_some(),
            started: Instant::now(),
            elapsed: [Duration::ZERO; 5],
            calls: [0; 5],
            reused: 0,
        }
    }
    fn measure<T>(&mut self, stage: usize, f: impl FnOnce() -> T) -> T {
        if !self.enabled {
            return f();
        }
        let start = Instant::now();
        let value = f();
        self.elapsed[stage] += start.elapsed();
        self.calls[stage] += 1;
        value
    }
}
impl Drop for Profile {
    fn drop(&mut self) {
        if self.enabled {
            eprintln!(
                "HTN_PROFILE total_ms={:.3} critical_path_reused={}",
                self.started.elapsed().as_secs_f64() * 1000.,
                self.reused
            );
            for (i, name) in [
                "preprocess",
                "critical_path",
                "flaw_selection",
                "refinement",
                "missing_support",
            ]
            .iter()
            .enumerate()
            {
                eprintln!(
                    "HTN_PROFILE stage={name} calls={} ms={:.3}",
                    self.calls[i],
                    self.elapsed[i].as_secs_f64() * 1000.
                );
            }
        }
    }
}

/// Reused across evaluations, never retained by queued plans.
#[derive(Default)]
struct TimingScratch {
    tasks: Vec<Occurrence>,
    starts: Vec<u128>,
    ends: Vec<u128>,
    done: Vec<bool>,
    stack: Vec<(usize, usize)>,
    finished: Vec<usize>,
    tails: Vec<u128>,
}

/// Static minimum span of a finite decomposition. None is unproductive, not zero.
#[derive(Debug)]
pub struct CriticalPathTdg {
    spans: Vec<Option<u128>>,
}

type EarliestTiming = (u128, Vec<(usize, u128)>);

fn longest(weights: &[u128], edges: &[(usize, usize)]) -> u128 {
    let mut incoming = vec![0; weights.len()];
    let mut outgoing = vec![Vec::new(); weights.len()];
    for &(a, b) in edges {
        incoming[b] += 1;
        outgoing[a].push(b);
    }
    let mut ready: Vec<_> = (0..weights.len()).filter(|&i| incoming[i] == 0).collect();
    let mut end = weights.to_vec();
    let mut result = 0;
    while let Some(a) = ready.pop() {
        result = result.max(end[a]);
        for &b in &outgoing[a] {
            end[b] = end[b].max((end[a] + weights[b]).min(COST_CAP));
            incoming[b] -= 1;
            if incoming[b] == 0 {
                ready.push(b);
            }
        }
    }
    result
}

impl CriticalPathTdg {
    pub fn new(problem: &Problem) -> Self {
        Self::with_deadline(problem, None).unwrap()
    }

    pub(crate) fn with_deadline(problem: &Problem, deadline: Option<Instant>) -> Option<Self> {
        let mut parents = vec![Vec::new(); problem.tasks.len()];
        let mut pending = Vec::new();
        let mut queue = BinaryHeap::new();
        for t in 0..problem.actions.len() {
            queue.push(Reverse((problem.duration(t) as u128, t)));
        }
        for (m, method) in problem.methods.iter().enumerate() {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return None;
            }
            pending.push(method.subtasks.len());
            for &t in &method.subtasks {
                parents[t].push(m);
            }
            if method.subtasks.is_empty() {
                queue.push(Reverse((0, method.task)));
            }
        }
        let mut spans = vec![None; problem.tasks.len()];
        // A method's span is monotone and at least every child span. Therefore
        // generalized Dijkstra settling is valid, including zero/recursive exits.
        while let Some(Reverse((span, task))) = queue.pop() {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return None;
            }
            if spans[task].is_some() {
                continue;
            }
            spans[task] = Some(span);
            for &m in &parents[task] {
                pending[m] -= 1;
                if pending[m] == 0 {
                    let method = &problem.methods[m];
                    let weights: Vec<_> =
                        method.subtasks.iter().map(|&t| spans[t].unwrap()).collect();
                    queue.push(Reverse((longest(&weights, &method.orderings), method.task)));
                }
            }
        }
        Some(Self { spans })
    }

    pub fn task_span(&self, task: TaskId) -> Option<u128> {
        self.spans[task]
    }

    /// Total makespan bound, including committed primitives. Do not add cost g.
    pub fn bound(&self, plan: &Plan) -> Option<u128> {
        self.evaluate(plan, None, &mut TimingScratch::default())
            .unwrap()
    }

    // An iterative DFS computes each occurrence's earliest end after its
    // predecessors. Scan each occurrence's predecessor row once; completed
    // dependencies are memoized within this evaluation. The explicit stack
    // avoids recursion limits and all scratch is O(n), reused across nodes.
    fn evaluate(
        &self,
        plan: &Plan,
        deadline: Option<Instant>,
        scratch: &mut TimingScratch,
    ) -> Option<Option<u128>> {
        scratch.tasks.clear();
        scratch.tasks.extend(plan.tasks().copied());
        let n = scratch.tasks.len();
        if scratch.tasks.iter().any(|t| self.spans[t.task].is_none()) {
            return Some(None);
        }
        scratch.starts.clear();
        scratch.starts.resize(n, 0);
        scratch.ends.clear();
        scratch.ends.resize(n, 0);
        scratch.done.clear();
        scratch.done.resize(n, false);
        scratch.stack.clear();
        scratch.finished.clear();
        let mut span = 0;
        for root in 0..n {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return None;
            }
            if scratch.done[root] {
                continue;
            }
            scratch.stack.push((root, 0));
            while let Some(&(v, next)) = scratch.stack.last() {
                if next == n {
                    let end = (scratch.starts[v] + self.spans[scratch.tasks[v].task].unwrap())
                        .min(COST_CAP);
                    scratch.ends[v] = end;
                    scratch.done[v] = true;
                    scratch.finished.push(v);
                    span = span.max(end);
                    scratch.stack.pop();
                    continue;
                }
                if plan.ordered_before(scratch.tasks[next].id, scratch.tasks[v].id) {
                    if !scratch.done[next] {
                        if deadline.is_some_and(|d| Instant::now() >= d) {
                            return None;
                        }
                        scratch.stack.push((next, 0));
                        continue;
                    }
                    scratch.starts[v] = scratch.starts[v].max(scratch.ends[next]);
                }
                scratch.stack.last_mut().unwrap().1 += 1;
            }
        }
        Some(Some(span))
    }

    fn heuristic(
        &self,
        plan: &Plan,
        causal: Option<(&Problem, &Tdg)>,
        deadline: Option<Instant>,
        scratch: &mut TimingScratch,
        stats: &mut Stats,
    ) -> Option<Option<u128>> {
        let Some(base) = self.evaluate(plan, deadline, scratch)? else {
            return Some(None);
        };
        let Some((problem, tdg)) = causal.filter(|_| plan.open.is_some()) else {
            return Some(Some(base));
        };
        stats.causal_makespan_evaluated += 1;
        let bound = self.support_arrival_bound(problem, plan, tdg, deadline, scratch)?;
        match bound {
            Some(bound) => {
                stats.causal_makespan_raised += usize::from(bound > base);
                Some(Some(base.max(bound)))
            }
            None => {
                stats.causal_makespan_pruned += 1;
                Some(None)
            }
        }
    }

    // Every completion supplies an open condition from an eligible occurrence
    // or INIT. An existing primitive cannot finish before its structural end;
    // a future descendant cannot finish before its ancestor's start plus the
    // minimum primitive duration (zero when auxiliaries are explicitly timed).
    // The minimum over those alternatives lower-bounds support arrival. Add
    // the consumer's mandatory ordered tail, then MAX across open conditions:
    // support can be shared, and unrelated effects need not be serialized.
    // Missing support proves a dead end; delete threats are left to refinement.
    // This is one structural pass, not a fixed point over causal dependencies.
    fn support_arrival_bound(
        &self,
        problem: &Problem,
        plan: &Plan,
        tdg: &Tdg,
        deadline: Option<Instant>,
        scratch: &mut TimingScratch,
    ) -> Option<Option<u128>> {
        if plan.support_focus.is_none()
            && plan
                .open_conditions()
                .all(|o| problem.initial.binary_search(&o.fact).is_ok())
        {
            return Some(Some(0));
        }
        let n = scratch.tasks.len();
        scratch.tails.clear();
        scratch.tails.resize(n, 0);
        // DFS completion order is topological even for zero-span compounds.
        for &i in scratch.finished.iter().rev() {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return None;
            }
            let tail = (0..n)
                .filter(|&j| plan.ordered_before(scratch.tasks[i].id, scratch.tasks[j].id))
                .map(|j| scratch.tails[j])
                .max()
                .unwrap_or(0);
            scratch.tails[i] = (self.spans[scratch.tasks[i].task].unwrap() + tail).min(COST_CAP);
        }
        let mut bound = 0;
        for open in plan.open_conditions() {
            if deadline.is_some_and(|d| Instant::now() >= d) {
                return None;
            }
            if refine::initial_supports(problem, plan, *open) {
                continue;
            }
            let mut earliest = None;
            for (i, task) in scratch.tasks.iter().enumerate() {
                if deadline.is_some_and(|d| Instant::now() >= d) {
                    return None;
                }
                if !refine::eligible_supporter(problem, plan, *open, *task, Some(tdg)) {
                    continue;
                }
                let arrival = if problem.tasks[task.task].primitive {
                    scratch.ends[i]
                } else {
                    (scratch.starts[i] + problem.minimum_duration() as u128).min(COST_CAP)
                };
                earliest = Some(earliest.map_or(arrival, |old: u128| old.min(arrival)));
            }
            let Some(earliest) = earliest else {
                return Some(None);
            };
            let tail = if open.consumer == GOAL_ID {
                0
            } else {
                let consumer = scratch
                    .tasks
                    .iter()
                    .position(|t| t.id == open.consumer)
                    .unwrap();
                scratch.tails[consumer]
            };
            bound = bound.max((earliest + tail).min(COST_CAP));
        }
        Some(Some(bound))
    }

    fn timing(&self, plan: &Plan, deadline: Option<Instant>) -> Option<Option<EarliestTiming>> {
        let mut scratch = TimingScratch::default();
        let Some(span) = self.evaluate(plan, deadline, &mut scratch)? else {
            return Some(None);
        };
        Some(Some((
            span,
            scratch
                .tasks
                .iter()
                .zip(scratch.starts)
                .map(|(t, s)| (t.id, s))
                .collect(),
        )))
    }
}

#[derive(Clone, Debug)]
pub struct Schedule {
    /// Earliest starts in the certified partial order, using Problem durations.
    pub starts: Vec<(usize, u64)>,
    pub orderings: Vec<(usize, usize)>,
    pub links: Vec<Link>,
    pub makespan: u64,
    pub optimal: bool,
}

/// Independent POCL certificate check: reconstruct order closure, verify every
/// inherited method order (including paths through empty children), and require
/// protected causal support for all preconditions and goals. Start times must
/// be the earliest schedule of this partial order. No layer interference test.
pub fn validate_schedule(
    problem: &Problem,
    certificate: &Certificate,
    schedule: &Schedule,
) -> Result<u64, String> {
    validate::validate(problem, certificate)?;
    let starts: HashMap<_, _> = schedule.starts.iter().copied().collect();
    let tasks: HashMap<_, _> = certificate.steps.iter().map(|s| (s.id, s.task)).collect();
    if starts.len() != schedule.starts.len()
        || starts.len() != tasks.len()
        || tasks.keys().any(|id| !starts.contains_key(id))
    {
        return Err("schedule must contain each primitive occurrence exactly once".into());
    }
    let mut ends = HashMap::new();
    for (&id, &task) in &tasks {
        ends.insert(
            id,
            starts[&id]
                .checked_add(problem.duration(task))
                .ok_or("makespan overflow")?,
        );
    }
    let span = ends.values().copied().max().unwrap_or(0);
    if span != schedule.makespan {
        return Err("incorrect schedule makespan".into());
    }
    let mut successors: HashMap<usize, HashSet<usize>> =
        tasks.keys().map(|&id| (id, HashSet::new())).collect();
    let mut incoming: HashMap<usize, usize> = tasks.keys().map(|&id| (id, 0)).collect();
    for &(a, b) in &schedule.orderings {
        if a == b || !tasks.contains_key(&a) || !tasks.contains_key(&b) || ends[&a] > starts[&b] {
            return Err("invalid schedule ordering".into());
        }
        if successors.get_mut(&a).unwrap().insert(b) {
            *incoming.get_mut(&b).unwrap() += 1;
        }
    }
    // Equal timestamps do not establish acyclicity when durations can be zero.
    let mut ready: Vec<_> = incoming
        .iter()
        .filter_map(|(&id, &n)| (n == 0).then_some(id))
        .collect();
    let mut ids = Vec::new();
    while let Some(a) = ready.pop() {
        ids.push(a);
        for &b in &successors[&a] {
            let n = incoming.get_mut(&b).unwrap();
            *n -= 1;
            if *n == 0 {
                ready.push(b);
            }
        }
    }
    if ids.len() != tasks.len() {
        return Err("cyclic schedule ordering".into());
    }
    for &a in ids.iter().rev() {
        let children: Vec<_> = successors[&a].iter().copied().collect();
        for b in children {
            let descendants = successors[&b].clone();
            successors.get_mut(&a).unwrap().extend(descendants);
        }
    }
    let before = |a, b| {
        a != b
            && (a == INIT_ID
                || b == GOAL_ID
                || successors.get(&a).is_some_and(|ss| ss.contains(&b)))
    };
    for &b in &ids {
        let earliest = ids
            .iter()
            .filter(|&&a| before(a, b))
            .map(|a| ends[a])
            .max()
            .unwrap_or(0);
        if starts[&b] != earliest {
            return Err("schedule is not the earliest partial-order schedule".into());
        }
    }
    // validate() already established a finite, occurrence-preserving method tree.
    let decompositions: HashMap<_, _> = certificate
        .decompositions
        .iter()
        .map(|d| (d.parent.id, d))
        .collect();
    let mut traversal = vec![];
    let mut pending = vec![certificate.root];
    while let Some(id) = pending.pop() {
        traversal.push(id);
        if let Some(d) = decompositions.get(&id) {
            pending.extend(d.children.iter().map(|c| c.id));
        }
    }
    let mut leaves: HashMap<usize, Vec<usize>> = HashMap::new();
    for id in traversal.into_iter().rev() {
        if tasks.contains_key(&id) {
            leaves.insert(id, vec![id]);
            continue;
        }
        let d = decompositions[&id];
        let m = &problem.methods[d.method];
        for a in 0..m.subtasks.len() {
            let mut reachable = HashSet::new();
            let mut todo = vec![a];
            while let Some(x) = todo.pop() {
                for &(_, b) in m.orderings.iter().filter(|&&(u, _)| u == x) {
                    if reachable.insert(b) {
                        todo.push(b);
                    }
                }
            }
            for b in reachable {
                for &x in &leaves[&d.children[a].id] {
                    for &y in &leaves[&d.children[b].id] {
                        if !before(x, y) {
                            return Err("partial order misses inherited method ordering".into());
                        }
                    }
                }
            }
        }
        let descendants = d
            .children
            .iter()
            .flat_map(|c| leaves[&c.id].iter().copied())
            .collect();
        leaves.insert(id, descendants);
    }
    let mut needed: HashSet<_> = tasks
        .iter()
        .flat_map(|(&id, &t)| {
            problem.actions[t]
                .preconditions
                .iter()
                .map(move |&f| (id, f))
        })
        .collect();
    needed.extend(problem.goal.iter().map(|&f| (GOAL_ID, f)));
    for link in &schedule.links {
        if !needed.contains(&(link.consumer, link.fact)) {
            return Err("unexpected or duplicate causal link".into());
        }
        let producer_valid = if link.producer == INIT_ID {
            problem.initial.contains(&link.fact)
        } else {
            tasks
                .get(&link.producer)
                .is_some_and(|&t| problem.actions[t].add.contains(&link.fact))
        };
        if !producer_valid || !before(link.producer, link.consumer) {
            return Err("invalid causal producer".into());
        }
        for (&id, &t) in &tasks {
            if id != link.producer
                && id != link.consumer
                && problem.actions[t].delete.contains(&link.fact)
                && !before(id, link.producer)
                && !before(link.consumer, id)
            {
                return Err("unprotected causal link".into());
            }
        }
        needed.remove(&(link.consumer, link.fact));
    }
    if !needed.is_empty() {
        return Err("missing causal support".into());
    }
    Ok(span)
}

// A deferred entry references the materialized parent, never another entry:
// reconstructing a child takes one refinement, not a chain of replays.
enum FrontierPlan {
    Materialized(Rc<Plan>),
    Deferred {
        parent: Rc<Plan>,
        refinement: Refinement,
    },
}

// Keep priorities and payloads in one heap: the old serial -> plan hash table
// duplicated every frontier key and paid hash-table capacity overhead.
struct Queued {
    key: Reverse<(u128, u128, usize)>,
    plan: FrontierPlan,
}
impl PartialEq for Queued {
    fn eq(&self, rhs: &Self) -> bool {
        self.key == rhs.key
    }
}
impl Eq for Queued {}
impl PartialOrd for Queued {
    fn partial_cmp(&self, rhs: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(rhs))
    }
}
impl Ord for Queued {
    fn cmp(&self, rhs: &Self) -> std::cmp::Ordering {
        self.key.cmp(&rhs.key)
    }
}

#[derive(Default)]
struct Frontier(BinaryHeap<Queued>);
impl Drop for Frontier {
    fn drop(&mut self) {
        if std::env::var_os("POTOROO_HTN_PROFILE").is_some() {
            let plans = self.0.iter().map(|entry| match &entry.plan {
                FrontierPlan::Materialized(plan) => plan,
                FrontierPlan::Deferred { parent, .. } => parent,
            });
            super::plan::profile_retained(
                plans,
                self.0.len(),
                self.0.capacity() * std::mem::size_of::<Queued>(),
            );
        }
    }
}

fn check_support(
    problem: &Problem,
    plan: &Plan,
    tdg: &Tdg,
    config: &Config,
    stats: &mut Stats,
) -> Option<bool> {
    if !(config.prune_missing_support || config.causal_makespan_bound) || plan.open.is_none() {
        return Some(true);
    }
    stats.missing_support_evaluated += 1;
    let supported = refine::has_support(problem, plan, tdg, config.deadline)?;
    if !supported {
        stats.missing_support_pruned += 1;
        stats.causal_makespan_pruned += usize::from(config.causal_makespan_bound);
    }
    Some(supported)
}

pub(crate) fn search(problem: &Problem, config: &Config) -> Result<SearchResult, String> {
    if config.tdg != TdgMode::Static
        || config.support_bound
        || config.relaxed_bound
        || config.astar_tie == AStarTieBreak::LargerG
    {
        return Err("makespan search currently supports static critical-path TDG and FIFO or modification ties; action-cost bound options do not apply".into());
    }
    let mut stats = Stats::default();
    let mut profile = Profile::new();
    let mut resources = super::resources::Monitor::new(config)?;
    macro_rules! stop {
        ($reason:expr) => {
            return Ok(SearchResult {
                outcome: Outcome::Stopped($reason),
                stats,
            })
        };
    }
    if let Some(reason) = resources.check(&mut stats, true) {
        stop!(reason);
    }
    stats.loaded_rss_kib = stats.peak_rss_kib;
    if config.frontier_limit == Some(0) {
        stop!(StopReason::FrontierLimit);
    }
    if config.node_limit == Some(0) {
        stop!(StopReason::NodeLimit);
    }
    let Some(cp) = profile.measure(0, || {
        CriticalPathTdg::with_deadline(problem, config.deadline)
    }) else {
        stop!(StopReason::Deadline);
    };
    if let Some(reason) = resources.check(&mut stats, true) {
        stop!(reason);
    }
    let Some(tdg) = profile.measure(0, || Tdg::with_deadline(problem, config.deadline)) else {
        stop!(StopReason::Deadline);
    };
    if let Some(reason) = resources.check(&mut stats, true) {
        stop!(reason);
    }
    let modification = if config.astar_tie == AStarTieBreak::Modification {
        let Some(graph) = profile.measure(0, || {
            ModificationTdg::with_deadline(problem, config.deadline)
        }) else {
            stop!(StopReason::Deadline);
        };
        Some(graph)
    } else {
        None
    };
    if let Some(reason) = resources.check(&mut stats, true) {
        stop!(reason);
    }
    let cycles = if config.unit_cycles == UnitCyclePolicy::Prune {
        let Some(cycles) = UnitCyclePruner::new(problem, config.deadline) else {
            stop!(StopReason::Deadline);
        };
        Some(cycles)
    } else {
        None
    };
    // Last-achiever/add-threat constraints preserve sequential witnesses but
    // can exclude optimal schedules with simultaneous redundant achievers.
    let flaws = if config.flaws == FlawSelection::Systematic {
        FlawSelection::Interleaved
    } else {
        config.flaws
    };
    if let Some(reason) = resources.check(&mut stats, true) {
        stop!(reason);
    }
    stats.preprocess_rss_kib = stats.peak_rss_kib;
    let mut timing_scratch = TimingScratch::default();
    let causal = config.causal_makespan_bound.then_some((problem, &tdg));
    let root = Rc::new(Plan::initial(problem));
    stats.generated = 1;
    match profile.measure(4, || {
        check_support(problem, &root, &tdg, config, &mut stats)
    }) {
        None => stop!(StopReason::Deadline),
        Some(false) => {
            return Ok(SearchResult {
                outcome: Outcome::NoSolution,
                stats,
            })
        }
        Some(true) => {}
    }
    let Some(timing) = profile.measure(1, || {
        cp.heuristic(
            &root,
            causal,
            config.deadline,
            &mut timing_scratch,
            &mut stats,
        )
    }) else {
        stop!(StopReason::Deadline);
    };
    let Some(bound) = timing else {
        stats.tdg_pruned += 1;
        return Ok(SearchResult {
            outcome: Outcome::NoSolution,
            stats,
        });
    };

    let secondary = modification.as_ref().map_or(0, |graph| {
        graph.remaining_effort(problem, &root).unwrap_or(u128::MAX)
    });
    // Effort is guidance only: never add it to the admissible makespan bound.
    let mut queue = Frontier::default();
    queue.0.push(Queued {
        key: Reverse((bound, secondary, 0)),
        plan: FrontierPlan::Materialized(root),
    });
    stats.max_queued = 1;
    let mut depth_cut = false;
    let mut last_f = None;
    let mut run = 0;
    while let Some(Queued {
        key: Reverse((bound, secondary, _serial)),
        plan: entry,
    }) = queue.0.pop()
    {
        if config.deadline.is_some_and(|d| Instant::now() >= d) {
            stop!(StopReason::Deadline);
        }
        if let Some(reason) = resources.check(&mut stats, false) {
            stop!(reason);
        }
        let plan = match entry {
            FrontierPlan::Materialized(plan) => plan,
            FrontierPlan::Deferred { parent, refinement } => Rc::new(
                profile
                    .measure(3, || refinement.apply(problem, &parent))?
                    .ok_or("replaying an accepted refinement became inconsistent")?,
            ),
        };
        stats.expanded += 1;
        if last_f == Some(bound) {
            stats.equal_f_expanded += 1;
            run += 1;
        } else {
            last_f = Some(bound);
            run = 1;
        }
        stats.max_f_plateau = stats.max_f_plateau.max(run);
        if plan.compound(problem).is_none()
            && plan.open.is_none()
            && plan.threat(problem, false).is_none()
        {
            let Some(Some((span, starts))) =
                profile.measure(1, || cp.timing(&plan, config.deadline))
            else {
                stop!(StopReason::Deadline);
            };
            if span != bound {
                return Err(
                    "critical-path queue bound disagrees with completed POCL makespan".into(),
                );
            }
            let mut orderings = Vec::new();
            for a in plan.tasks() {
                for b in plan.tasks() {
                    if plan.ordered_before(a.id, b.id) {
                        orderings.push((a.id, b.id));
                    }
                }
            }
            let schedule = Schedule {
                orderings,
                links: plan.links().copied().collect(),
                starts: starts
                    .into_iter()
                    .map(|(id, s)| Ok((id, u64::try_from(s).map_err(|_| "makespan overflow")?)))
                    .collect::<Result<_, String>>()?,
                makespan: u64::try_from(span).map_err(|_| "makespan overflow")?,
                optimal: !depth_cut,
            };
            let mut certificate = Certificate {
                root: 1,
                steps: plan.linearization(),
                decompositions: plan.decompositions().cloned().collect(),
            };
            let times: HashMap<_, _> = schedule.starts.iter().copied().collect();
            // Stable sorting retains the topological linearization at equal
            // timestamps, including zero-duration producers and guards.
            certificate.steps.sort_by_key(|s| times[&s.id]);
            let cost = validate::validate(problem, &certificate)?;
            validate_schedule(problem, &certificate, &schedule)?;
            return Ok(SearchResult {
                outcome: Outcome::Solved(Solution {
                    plan,
                    certificate,
                    cost,
                    cost_optimal: false,
                    schedule: Some(schedule),
                }),
                stats,
            });
        }
        let Some(choices) = profile.measure(2, || {
            refine::choices(problem, &plan, flaws, Some(&tdg), config.deadline)
        }) else {
            stop!(StopReason::Deadline);
        };
        for refinement in choices {
            if let Some(reason) = resources.check(&mut stats, false) {
                stop!(reason);
            }
            if config.deadline.is_some_and(|d| Instant::now() >= d) {
                stop!(StopReason::Deadline);
            }
            if let (Some(cycles), Refinement::Decompose { parent, method, .. }) =
                (&cycles, refinement)
            {
                match cycles.prunes(problem, &plan, parent, method, config.deadline) {
                    None => {
                        stop!(StopReason::Deadline);
                    }
                    Some(true) => {
                        stats.unit_cycles_pruned += 1;
                        continue;
                    }
                    _ => {}
                }
            }
            let Some(child) = profile.measure(3, || refinement.apply(problem, &plan))? else {
                continue;
            };
            if config
                .max_depth
                .is_some_and(|d| child.refinement_depth() > d)
            {
                depth_cut = true;
                continue;
            }
            if config.node_limit.is_some_and(|n| stats.generated >= n) {
                stop!(StopReason::NodeLimit);
            }
            match profile.measure(4, || {
                check_support(problem, &child, &tdg, config, &mut stats)
            }) {
                None => stop!(StopReason::Deadline),
                Some(false) => continue,
                Some(true) => {}
            }
            let h = if !matches!(refinement, Refinement::Decompose { .. })
                && Rc::ptr_eq(&plan.orderings, &child.orderings)
            {
                // No occurrence changed, and refine() retained the identical
                // immutable order closure. Links alone do not change this TDG
                // relaxation, although their threats still require refinement.
                // Removing an open condition cannot increase the causal bound:
                // remaining opens keep their candidates, arrival times and tails.
                profile.reused += 1;
                bound
            } else {
                let Some(timing) = profile.measure(1, || {
                    cp.heuristic(
                        &child,
                        causal,
                        config.deadline,
                        &mut timing_scratch,
                        &mut stats,
                    )
                }) else {
                    stop!(StopReason::Deadline);
                };
                let Some(h) = timing else {
                    stats.tdg_pruned += 1;
                    continue;
                };
                h
            };
            if config.frontier_limit.is_some_and(|n| queue.0.len() >= n) {
                stop!(StopReason::FrontierLimit);
            }
            stats.generated += 1;
            match refinement {
                Refinement::Decompose { for_support, .. } => {
                    stats.decompositions += 1;
                    stats.support_decompositions += usize::from(for_support);
                }
                Refinement::Support(..) => stats.causal_links += 1,
                Refinement::Order(..) => stats.threat_orderings += 1,
            }
            let child_secondary = modification.as_ref().map_or(0, |graph| {
                graph.after_refinement(problem, &child, refinement, secondary)
            });
            let entry = if config.defer_makespan_frontier {
                FrontierPlan::Deferred {
                    parent: Rc::clone(&plan),
                    refinement,
                }
            } else {
                FrontierPlan::Materialized(Rc::new(child))
            };
            queue.0.push(Queued {
                key: Reverse((h.max(bound), child_secondary, stats.generated)),
                plan: entry,
            });
            stats.max_queued = stats.max_queued.max(queue.0.len());
        }
    }
    Ok(SearchResult {
        outcome: if depth_cut {
            Outcome::Stopped(StopReason::DepthLimit)
        } else {
            Outcome::NoSolution
        },
        stats,
    })
}

#[cfg(test)]
mod tests {
    use super::super::{Action, Method, Task};
    use super::*;

    fn fixture(empty_supporter: bool) -> (Problem, Plan) {
        let actions = vec![
            Action {
                cost: 0,
                preconditions: vec![],
                add: vec![],
                delete: vec![],
            },
            Action {
                cost: 99,
                preconditions: vec![],
                add: vec![0],
                delete: vec![],
            },
            Action {
                cost: 1,
                preconditions: vec![0],
                add: vec![],
                delete: vec![],
            },
        ];
        let mut methods = vec![
            Method {
                name: "support".into(),
                task: 3,
                subtasks: vec![1],
                orderings: vec![],
            },
            Method {
                name: "root".into(),
                task: 4,
                subtasks: vec![0, 0, 3, 2, 0],
                orderings: vec![(0, 1), (1, 2), (3, 4)],
            },
        ];
        if empty_supporter {
            methods.push(Method {
                name: "empty".into(),
                task: 3,
                subtasks: vec![],
                orderings: vec![],
            });
        }
        let p = Problem::new(
            vec!["f".into()],
            actions,
            (0..5)
                .map(|i| Task {
                    name: format!("t{i}"),
                    primitive: i < 3,
                })
                .collect(),
            methods,
            vec![],
            vec![],
            4,
        )
        .unwrap();
        let root = Plan::initial(&p);
        let plan = root
            .decompose(&p, *root.tasks().next().unwrap(), 1)
            .unwrap()
            .unwrap();
        (p, plan)
    }

    #[test]
    fn support_arrival_includes_predecessors_and_consumer_tail_even_with_empty_exit() {
        for empty in [false, true] {
            let (p, plan) = fixture(empty);
            let cp = CriticalPathTdg::new(&p);
            let tdg = Tdg::new(&p);
            let mut scratch = TimingScratch::default();
            let mut stats = Stats::default();
            assert_eq!(cp.bound(&plan), Some(if empty { 2 } else { 3 }));
            assert_eq!(
                cp.heuristic(&plan, Some((&p, &tdg)), None, &mut scratch, &mut stats),
                Some(Some(5))
            );
            assert_eq!(stats.causal_makespan_raised, 1);
            // The exact solution uses five unit-duration actions regardless of cost.
            let result = search(
                &p,
                &Config {
                    causal_makespan_bound: true,
                    ..Config::default()
                },
            )
            .unwrap();
            let Outcome::Solved(solution) = result.outcome else {
                panic!("expected solution")
            };
            assert_eq!(solution.schedule.unwrap().makespan, 5);
        }
    }

    #[test]
    fn supporter_loss_and_order_incompatibility_prune_but_initial_support_survives() {
        let (mut p, plan) = fixture(true);
        let cp = CriticalPathTdg::new(&p);
        let tdg = Tdg::new(&p);
        let mut scratch = TimingScratch::default();
        let mut stats = Stats::default();
        let producer = *plan.tasks().find(|t| t.task == 3).unwrap();
        let consumer = plan.tasks().find(|t| t.task == 2).unwrap().id;
        let ordered = plan.order(consumer, producer.id).unwrap();
        let empty = plan.decompose(&p, producer, 2).unwrap().unwrap();
        for dead in [&ordered, &empty] {
            assert_eq!(refine::has_support(&p, dead, &tdg, None), Some(false));
            assert_eq!(
                cp.heuristic(dead, Some((&p, &tdg)), None, &mut scratch, &mut stats),
                Some(None)
            );
        }
        p.initial.push(0);
        assert_eq!(refine::has_support(&p, &empty, &tdg, None), Some(true));
        assert_eq!(
            refine::has_support(&p, &empty, &tdg, Some(Instant::now())),
            None
        );
        assert_eq!(
            cp.heuristic(&empty, Some((&p, &tdg)), None, &mut scratch, &mut stats),
            Some(cp.bound(&empty))
        );
        assert_eq!(
            cp.heuristic(
                &plan,
                Some((&p, &tdg)),
                Some(Instant::now()),
                &mut scratch,
                &mut stats
            ),
            None
        );
        assert_eq!(
            cp.heuristic(&plan, Some((&p, &tdg)), None, &mut scratch, &mut stats),
            Some(cp.bound(&plan))
        );
    }
    #[test]
    fn missing_support_focus_applies_only_to_selected_open_and_excludes_self() {
        use super::super::plan::{OpenCondition, SupportFocus};
        let (mut p, mut plan) = fixture(false);
        // The focused consumer needs f; its candidate compound may supply f.
        // Another newly exposed open condition uses INIT, outside that focus.
        p.facts.push("initial-only".into());
        p.initial.push(1);
        let consumer = plan.tasks().find(|t| t.task == 2).unwrap().id;
        let producer = *plan.tasks().find(|t| t.task == 3).unwrap();
        plan.support_focus = Some(Rc::new(SupportFocus {
            open: OpenCondition { consumer, fact: 0 },
            candidates: vec![producer],
        }));
        plan.open = crate::chain::cons(
            OpenCondition {
                consumer: GOAL_ID,
                fact: 1,
            },
            plan.open.clone(),
        );
        let tdg = Tdg::new(&p);
        assert_eq!(refine::has_support(&p, &plan, &tdg, None), Some(true));
        // INIT adding f cannot rescue an empty committed candidate subtree.
        p.initial.insert(0, 0);
        Rc::make_mut(plan.support_focus.as_mut().unwrap())
            .candidates
            .clear();
        assert_eq!(refine::has_support(&p, &plan, &tdg, None), Some(false));
        plan.support_focus = None;
        p.initial.remove(0);
        p.actions[2].add.push(0);
        let tdg = Tdg::new(&p);
        let blocked = plan.order(consumer, producer.id).unwrap();
        assert_eq!(refine::has_support(&p, &blocked, &tdg, None), Some(false));
    }
}
