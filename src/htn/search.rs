//! Queue policies over HTN refinements. The original breadth-first baseline
//! remains available; TDG A* orders by committed plus remaining primitive cost.
use std::cmp::Ordering;
use std::collections::{BinaryHeap, VecDeque};
use std::rc::Rc;
use std::time::Instant;

use super::model::Problem;
use super::modification::ModificationTdg;
use super::plan::Plan;
use super::refine::{self, FlawSelection, Refinement};
use super::relaxed::RelaxedBound;
use super::support::SupportBound;
use super::tdg::{Recompute, Tdg, TdgMode, COST_CAP};
use super::tdg_cache::BoundCache;
use super::unit_cycles::{UnitCyclePolicy, UnitCyclePruner};
use super::validate::{self, Certificate};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum SearchStrategy {
    /// Fair breadth-first search over refinement depth, ignoring action cost.
    #[default]
    #[value(name = "bfs")]
    BreadthFirst,
    /// TDG g+h. A returned solution is optimal unless depth cutoffs occurred.
    #[value(name = "astar")]
    AStar,
    /// TDG h only; satisficing, with no optimality guarantee.
    #[value(name = "gbfs")]
    Greedy,
    /// Minimum unit-duration POCL makespan using critical-path TDG.
    #[value(name = "makespan")]
    Makespan,
}

/// Secondary ordering within an equal objective bound (cost or makespan). None of these
/// policies changes the cost bound or resolves infinite recursive plateaus.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum AStarTieBreak {
    /// Preserve insertion order.
    #[default]
    Fifo,
    /// Prefer greater committed primitive cost (equivalently, smaller h).
    LargerG,
    /// Prefer fewer estimated remaining decompositions and causal links.
    Modification,
}

#[derive(Clone, Debug, Default)]
pub struct Config {
    /// Maximum generated nodes, including the initial node.
    pub node_limit: Option<usize>,
    /// Optional incomplete depth bound. Exhaustion after a cutoff is a limit.
    pub max_depth: Option<usize>,
    pub deadline: Option<Instant>,
    pub strategy: SearchStrategy,
    pub flaws: FlawSelection,
    pub tdg: TdgMode,
    /// Affects A* and makespan; makespan accepts FIFO or modification.
    pub astar_tie: AStarTieBreak,
    /// Optional reduction of decomposition histories; preserves primitive plans.
    pub unit_cycles: UnitCyclePolicy,
    /// Strengthen the TDG cost bound with necessary future causal supporters.
    pub support_bound: bool,
    /// Add cached, lazy h_max; share propagation when TDG also needs evaluation.
    pub relaxed_bound: bool,
    /// Makespan only: retain a parent plus refinement instead of each child plan.
    pub defer_makespan_frontier: bool,
    /// Makespan only: bound open support arrival plus the consumer's ordered tail.
    pub causal_makespan_bound: bool,
    /// Makespan only: reject opens with no eligible supporter, without timing.
    pub prune_missing_support: bool,
    /// Maximum live frontier entries; checked before insertion.
    pub frontier_limit: Option<usize>,
    /// Soft process RSS budget in MiB, sampled during HTN search (Linux).
    pub memory_limit_mib: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopReason {
    NodeLimit,
    DepthLimit,
    Deadline,
    FrontierLimit,
    MemoryLimit,
}

#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub generated: usize,
    pub expanded: usize,
    pub decompositions: usize,
    /// Decompositions requested to expose a future causal supporter.
    pub support_decompositions: usize,
    pub causal_links: usize,
    pub threat_orderings: usize,
    pub tdg_pruned: usize,
    pub tdg_recomputed: usize,
    /// Lazy evaluations whose stronger bound required another queue insertion.
    pub tdg_requeued: usize,
    pub tdg_cache_hits: usize,
    pub cost_bound_pruned: usize,
    /// Unary cycle-closing refinements discarded before allocating a child.
    pub unit_cycles_pruned: usize,
    pub support_evaluated: usize,
    /// Distinct fact tables computed, including recomputations after eviction.
    pub support_tables: usize,
    pub support_cache_hits: usize,
    /// Partial plans with no eligible current or future causal supporter.
    pub support_pruned: usize,
    /// h_max computations, excluding active-task-set cache hits.
    pub relaxed_evaluated: usize,
    pub relaxed_cache_hits: usize,
    /// TDG evaluations reusing h_max's hierarchy closure and executability.
    pub relaxed_shared: usize,
    /// Lazy evaluations including h_max that raised a queued priority.
    pub relaxed_requeued: usize,
    /// Partial plans with relaxed-unreachable goals/committed preconditions.
    pub relaxed_pruned: usize,
    pub causal_makespan_evaluated: usize,
    pub causal_makespan_raised: usize,
    pub causal_makespan_pruned: usize,
    pub missing_support_evaluated: usize,
    pub missing_support_pruned: usize,
    pub loaded_rss_kib: u64,
    pub peak_rss_kib: u64,
    pub preprocess_rss_kib: u64,
    pub max_queued: usize,
    /// A* expansions with the same f as the preceding expansion; excludes requeues.
    pub equal_f_expanded: usize,
    /// Largest consecutive run of A* expansions with the same f, including goals.
    pub max_f_plateau: usize,
}

#[derive(Debug)]
pub struct Solution {
    pub plan: Rc<Plan>,
    pub certificate: Certificate,
    pub cost: u64,
    pub cost_optimal: bool,
    pub schedule: Option<super::makespan::Schedule>,
}

#[derive(Debug)]
pub enum Outcome {
    Solved(Solution),
    NoSolution,
    Stopped(StopReason),
}

#[derive(Debug)]
pub struct SearchResult {
    pub outcome: Outcome,
    pub stats: Stats,
}

struct Evaluator {
    index: Recompute,
    cache: Option<BoundCache>,
}

impl Evaluator {
    fn bound(
        &mut self,
        problem: &Problem,
        plan: &Plan,
        tdg: &Tdg,
        relaxed: Option<&mut RelaxedBound>,
        deadline: Option<Instant>,
        stats: &mut Stats,
    ) -> Option<Option<u128>> {
        let key = self.cache.as_ref().map(|_| BoundCache::key(plan));
        if deadline.is_some_and(|d| Instant::now() >= d) {
            return None;
        }
        if let (Some(cache), Some(key)) = (&self.cache, &key) {
            if let Some(bound) = cache.get(key) {
                stats.tdg_cache_hits += 1;
                return Some(bound);
            }
        }
        stats.tdg_recomputed += 1;
        let bound = if let Some(relaxed) = relaxed {
            relaxed.with_tdg(problem, plan, tdg, &mut self.index, deadline, stats)?
        } else {
            self.index.remaining_cost(problem, plan, tdg, deadline)?
        };
        // Cancellation is not a bound and is never cached.
        // With h_max enabled this cache stores the combined bound, using the
        // full multiset because TDG still counts repeated compound occurrences.
        if let (Some(cache), Some(key)) = (&mut self.cache, key) {
            cache.insert(key, bound);
        }
        Some(bound)
    }
}

struct Node {
    plan: Rc<Plan>,
    h: u128,
    pending_tdg: bool,
    pending_relaxed: bool,
}

struct Queued {
    // Action-cost priority, secondary guidance, then stable FIFO ties.
    key: (u128, u128, usize),
    node: Node,
}
impl PartialEq for Queued {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}
impl Eq for Queued {}
impl PartialOrd for Queued {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Queued {
    fn cmp(&self, other: &Self) -> Ordering {
        other.key.cmp(&self.key)
    }
}

enum Frontier {
    Fifo(VecDeque<Node>),
    Guided(BinaryHeap<Queued>),
}
impl Frontier {
    fn push(&mut self, node: Node, strategy: SearchStrategy, secondary: u128, serial: usize) {
        match self {
            Self::Fifo(q) => q.push_back(node),
            Self::Guided(q) => {
                let score = if strategy == SearchStrategy::AStar {
                    node.plan.cost() as u128 + node.h
                } else {
                    node.h
                };
                q.push(Queued {
                    key: (score, secondary, serial),
                    node,
                });
            }
        }
    }
    fn pop(&mut self) -> Option<(Node, u128, usize)> {
        match self {
            Self::Fifo(q) => q.pop_front().map(|node| (node, 0, 0)),
            Self::Guided(q) => q.pop().map(|entry| (entry.node, entry.key.1, entry.key.2)),
        }
    }
    fn len(&self) -> usize {
        match self {
            Self::Fifo(q) => q.len(),
            Self::Guided(q) => q.len(),
        }
    }
}

/// Returns an error for internal/cost failures, never an unsolvability claim.
/// A*/GBFS can starve higher-cost solutions behind infinite recursive plateaus;
/// breadth-first remains the fair finite-solution baseline.
/// See also Yousefi et al., ICAPS 2025, on zero-cost recursive cycles in HTNs:
/// https://yousefi.ai/static/papers/Yousefi2025Incompleteness.pdf
pub fn search(problem: &Problem, config: &Config) -> Result<SearchResult, String> {
    if config.strategy == SearchStrategy::Makespan {
        return super::makespan::search(problem, config);
    }
    if config.causal_makespan_bound || config.prune_missing_support {
        return Err(
            "causal makespan bound / missing-support pruning requires --search makespan".into(),
        );
    }
    let mut stats = Stats::default();
    let mut resources = super::resources::Monitor::new(config)?;
    macro_rules! resource_check {
        ($force:expr) => {
            if let Some(reason) = resources.check(&mut stats, $force) {
                return Ok(SearchResult {
                    outcome: Outcome::Stopped(reason),
                    stats,
                });
            }
        };
    }
    resource_check!(true);
    stats.loaded_rss_kib = stats.peak_rss_kib;
    if config.frontier_limit == Some(0) {
        return Ok(SearchResult {
            outcome: Outcome::Stopped(StopReason::FrontierLimit),
            stats,
        });
    }
    let expired = || config.deadline.is_some_and(|d| Instant::now() >= d);
    if expired() {
        return Ok(SearchResult {
            outcome: Outcome::Stopped(StopReason::Deadline),
            stats,
        });
    }
    if config.node_limit == Some(0) {
        return Ok(SearchResult {
            outcome: Outcome::Stopped(StopReason::NodeLimit),
            stats,
        });
    }
    // The original decomposition-first BFS needs neither TDG preprocessing nor
    // effect summaries, making it a useful independent research baseline.
    let tdg = if config.flaws != FlawSelection::DecompositionFirst
        || config.strategy != SearchStrategy::BreadthFirst
        || config.tdg != TdgMode::Static
        || config.support_bound
        || config.relaxed_bound
    {
        let Some(graph) = Tdg::with_deadline(problem, config.deadline) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        Some(graph)
    } else {
        None
    };
    resource_check!(true);
    let astar_tie = if config.strategy == SearchStrategy::AStar {
        config.astar_tie
    } else {
        AStarTieBreak::Fifo
    };
    resource_check!(true);
    let modification = if astar_tie == AStarTieBreak::Modification {
        let Some(graph) = ModificationTdg::with_deadline(problem, config.deadline) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        Some(graph)
    } else {
        None
    };
    resource_check!(true);
    let mut recompute = if config.tdg != TdgMode::Static {
        let Some(index) = Recompute::new(problem, config.deadline) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        Some(Evaluator {
            index,
            cache: (config.tdg == TdgMode::LazyCached).then(BoundCache::default),
        })
    } else {
        None
    };
    resource_check!(true);
    let mut support = if config.support_bound {
        let Some(index) = SupportBound::new(problem, tdg.as_ref().unwrap(), config.deadline) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        Some(index)
    } else {
        None
    };
    resource_check!(true);
    let mut relaxed = if config.relaxed_bound {
        let Some(index) = RelaxedBound::new(problem, config.deadline) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        Some(index)
    } else {
        None
    };
    resource_check!(true);
    let unit_cycles = if config.unit_cycles == UnitCyclePolicy::Prune {
        let Some(index) = UnitCyclePruner::new(problem, config.deadline) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        Some(index).filter(UnitCyclePruner::has_cycles)
    } else {
        None
    };
    resource_check!(true);
    stats.preprocess_rss_kib = stats.peak_rss_kib;
    let mut queue = if config.strategy == SearchStrategy::BreadthFirst {
        Frontier::Fifo(VecDeque::new())
    } else {
        Frontier::Guided(BinaryHeap::new())
    };
    let initial = Rc::new(Plan::initial(problem));
    stats.generated = 1;
    let h = if let Some(index) = &mut recompute {
        let Some(bound) = index.bound(
            problem,
            &initial,
            tdg.as_ref().unwrap(),
            relaxed.as_mut(),
            config.deadline,
            &mut stats,
        ) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        bound
    } else {
        tdg.as_ref()
            .map_or(Some(0), |g| g.remaining_cost(problem, &initial))
    };
    let Some(mut h) = h else {
        stats.tdg_pruned += 1;
        return Ok(SearchResult {
            outcome: Outcome::NoSolution,
            stats,
        });
    };
    if let Some(index) = &mut support {
        let Some(bound) = index.remaining_cost(
            problem,
            &initial,
            tdg.as_ref().unwrap(),
            config.deadline,
            &mut stats,
        ) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        let Some(bound) = bound else {
            stats.support_pruned += 1;
            return Ok(SearchResult {
                outcome: Outcome::NoSolution,
                stats,
            });
        };
        // Both bounds charge the same future primitives. Sum would double-count.
        h = h.max(bound);
    }
    if let Some(index) = relaxed.as_mut().filter(|_| recompute.is_none()) {
        let Some(bound) = index.remaining_cost(
            problem,
            &initial,
            tdg.as_ref().unwrap(),
            config.deadline,
            &mut stats,
        ) else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        let Some(bound) = bound else {
            stats.relaxed_pruned += 1;
            return Ok(SearchResult {
                outcome: Outcome::NoSolution,
                stats,
            });
        };
        h = h.max(bound);
    }
    if initial.cost() as u128 + h >= COST_CAP {
        return Err("HTN plan cost overflow: TDG lower bound exceeds u64".into());
    }
    let secondary = match astar_tie {
        AStarTieBreak::Fifo => 0,
        AStarTieBreak::LargerG => (u64::MAX - initial.cost()) as u128,
        AStarTieBreak::Modification => modification
            .as_ref()
            .unwrap()
            .remaining_effort(problem, &initial)
            .unwrap_or(u128::MAX),
    };
    queue.push(
        Node {
            plan: initial,
            h,
            pending_tdg: false,
            pending_relaxed: false,
        },
        config.strategy,
        secondary,
        0,
    );
    stats.max_queued = 1;
    let mut depth_cut = false;
    let mut cost_cut = false;
    let mut last_f = None;
    let mut f_run = 0;
    while let Some((mut node, secondary, serial)) = queue.pop() {
        resource_check!(false);
        if expired() {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        }
        if node.pending_tdg || node.pending_relaxed {
            let pending_tdg = node.pending_tdg;
            let pending_relaxed = node.pending_relaxed;
            let evaluation = if pending_tdg {
                recompute.as_mut().unwrap().bound(
                    problem,
                    &node.plan,
                    tdg.as_ref().unwrap(),
                    relaxed.as_mut(),
                    config.deadline,
                    &mut stats,
                )
            } else {
                relaxed.as_mut().unwrap().remaining_cost(
                    problem,
                    &node.plan,
                    tdg.as_ref().unwrap(),
                    config.deadline,
                    &mut stats,
                )
            };
            let Some(bound) = evaluation else {
                return Ok(SearchResult {
                    outcome: Outcome::Stopped(StopReason::Deadline),
                    stats,
                });
            };
            let Some(bound) = bound else {
                if pending_tdg {
                    stats.tdg_pruned += 1;
                } else {
                    stats.relaxed_pruned += 1;
                }
                continue;
            };
            if node.plan.cost() as u128 + bound >= COST_CAP {
                stats.cost_bound_pruned += 1;
                cost_cut = true;
                continue;
            }
            let previous = node.h;
            node.h = node.h.max(bound);
            node.pending_tdg = false;
            node.pending_relaxed = false;
            // OPEN always carries admissible lower bounds. A strengthened
            // priority must compete again before expansion or accepting a goal.
            // Keep the original serial, so equal-priority FIFO ties are stable.
            // BFS does not order by h and must not lose its refinement-depth order.
            if node.h > previous && config.strategy != SearchStrategy::BreadthFirst {
                stats.tdg_requeued += usize::from(pending_tdg);
                stats.relaxed_requeued += usize::from(pending_relaxed);
                queue.push(node, config.strategy, secondary, serial);
                continue;
            }
        }
        let Node {
            plan, h: parent_h, ..
        } = node;
        if config.strategy == SearchStrategy::AStar {
            let f = plan.cost() as u128 + parent_h;
            if last_f == Some(f) {
                stats.equal_f_expanded += 1;
                f_run += 1;
            } else {
                last_f = Some(f);
                f_run = 1;
            }
            stats.max_f_plateau = stats.max_f_plateau.max(f_run);
        }
        stats.expanded += 1;
        if plan.compound(problem).is_none()
            && plan.open.is_none()
            && plan.support_focus.is_none()
            && plan
                .threat(problem, config.flaws == FlawSelection::Systematic)
                .is_none()
        {
            let certificate = Certificate {
                root: 1,
                steps: plan.linearization(),
                decompositions: plan.decompositions().cloned().collect(),
            };
            let cost = validate::validate(problem, &certificate)
                .map_err(|e| format!("HTN solution failed independent validation: {e}"))?;
            if cost != plan.cost() {
                return Err("HTN committed cost disagrees with certificate".into());
            }
            return Ok(SearchResult {
                outcome: Outcome::Solved(Solution {
                    plan,
                    certificate,
                    cost,
                    cost_optimal: config.strategy == SearchStrategy::AStar && !depth_cut,
                    schedule: None,
                }),
                stats,
            });
        }
        let Some(choices) =
            refine::choices(problem, &plan, config.flaws, tdg.as_ref(), config.deadline)
        else {
            return Ok(SearchResult {
                outcome: Outcome::Stopped(StopReason::Deadline),
                stats,
            });
        };
        for refinement in choices {
            resource_check!(false);
            if expired() {
                return Ok(SearchResult {
                    outcome: Outcome::Stopped(StopReason::Deadline),
                    stats,
                });
            }
            if let (Some(index), Refinement::Decompose { parent, method, .. }) =
                (&unit_cycles, refinement)
            {
                match index.prunes(problem, &plan, parent, method, config.deadline) {
                    None => {
                        return Ok(SearchResult {
                            outcome: Outcome::Stopped(StopReason::Deadline),
                            stats,
                        });
                    }
                    Some(true) => {
                        stats.unit_cycles_pruned += 1;
                        continue;
                    }
                    Some(false) => {}
                }
            }
            if let (Some(graph), Refinement::Decompose { parent, method, .. }) = (&tdg, refinement)
            {
                match graph.replacement_cost(problem, &plan, parent, method) {
                    None => {
                        stats.tdg_pruned += 1;
                        continue;
                    }
                    Some(cost) if cost >= COST_CAP => {
                        // These branches cannot beat a representable solution.
                        // If all search fails, report an error, not unsolvability.
                        stats.cost_bound_pruned += 1;
                        cost_cut = true;
                        continue;
                    }
                    _ => {}
                }
            }
            let Some(child) = refinement.apply(problem, &plan)? else {
                continue;
            };
            if config.max_depth.is_some_and(|d| child.depth > d) {
                depth_cut = true;
                continue;
            }
            if config.node_limit.is_some_and(|n| stats.generated >= n) {
                return Ok(SearchResult {
                    outcome: Outcome::Stopped(StopReason::NodeLimit),
                    stats,
                });
            }
            let mut pending_tdg = false;
            // Links and orderings retain their evaluated parent's bound.
            let mut pending_relaxed =
                config.relaxed_bound && matches!(refinement, Refinement::Decompose { .. });
            let mut h = if let Refinement::Decompose { parent, .. } = refinement {
                if let Some(index) = &mut recompute {
                    if problem.methods_by_task[parent.task].len() == 1 {
                        // The only method preserves the set of descendant actions.
                        // Its new primitive costs move from h into g (IJCAI 2017, §5.1).
                        parent_h
                            .checked_sub((child.cost() - plan.cost()) as u128)
                            .expect("single-method refinement preserves the relaxed total cost")
                    } else if matches!(config.tdg, TdgMode::Lazy | TdgMode::LazyCached) {
                        pending_tdg = true;
                        let structural = tdg
                            .as_ref()
                            .unwrap()
                            .remaining_cost(problem, &child)
                            .expect("productive method was checked before refinement");
                        // Any completion of the child also completes the parent.
                        // Preserve that total-cost lower bound while primitive
                        // costs move into g; never use an unchecked estimate as exact.
                        structural
                            .max(parent_h.saturating_sub((child.cost() - plan.cost()) as u128))
                    } else {
                        let Some(bound) = index.bound(
                            problem,
                            &child,
                            tdg.as_ref().unwrap(),
                            relaxed.as_mut(),
                            config.deadline,
                            &mut stats,
                        ) else {
                            return Ok(SearchResult {
                                outcome: Outcome::Stopped(StopReason::Deadline),
                                stats,
                            });
                        };
                        let Some(bound) = bound else {
                            stats.tdg_pruned += 1;
                            continue;
                        };
                        pending_relaxed = false; // Eager TDG also evaluated h_max.
                        bound
                    }
                } else {
                    tdg.as_ref().map_or(0, |g| {
                        g.remaining_cost(problem, &child)
                            .expect("productive method was checked before refinement")
                    })
                }
            } else {
                // Retain the parent's lower bound; support/order refinements
                // cannot reduce the cost of completing this partial plan.
                parent_h
            };
            if config.relaxed_bound {
                // Every completion also completes the parent. Preserve its
                // total-cost lower bound until the deferred evaluation runs.
                h = h.max(parent_h.saturating_sub((child.cost() - plan.cost()) as u128));
            }
            if let Some(index) = &mut support {
                let Some(bound) = index.remaining_cost(
                    problem,
                    &child,
                    tdg.as_ref().unwrap(),
                    config.deadline,
                    &mut stats,
                ) else {
                    return Ok(SearchResult {
                        outcome: Outcome::Stopped(StopReason::Deadline),
                        stats,
                    });
                };
                let Some(bound) = bound else {
                    stats.support_pruned += 1;
                    continue;
                };
                h = h.max(bound);
            }
            if child.cost() as u128 + h >= COST_CAP {
                stats.cost_bound_pruned += 1;
                cost_cut = true;
                continue;
            }
            if config.frontier_limit.is_some_and(|n| queue.len() >= n) {
                return Ok(SearchResult {
                    outcome: Outcome::Stopped(StopReason::FrontierLimit),
                    stats,
                });
            }
            stats.generated += 1;
            let child_secondary = match astar_tie {
                AStarTieBreak::Fifo => 0,
                AStarTieBreak::LargerG => (u64::MAX - child.cost()) as u128,
                AStarTieBreak::Modification => modification
                    .as_ref()
                    .unwrap()
                    .after_refinement(problem, &child, refinement, secondary),
            };
            match refinement {
                Refinement::Decompose { for_support, .. } => {
                    stats.decompositions += 1;
                    stats.support_decompositions += usize::from(for_support);
                }
                Refinement::Support(..) => stats.causal_links += 1,
                Refinement::Order(..) => stats.threat_orderings += 1,
            }
            queue.push(
                Node {
                    plan: Rc::new(child),
                    h,
                    pending_tdg,
                    pending_relaxed,
                },
                config.strategy,
                child_secondary,
                stats.generated,
            );
            stats.max_queued = stats.max_queued.max(queue.len());
        }
    }
    if cost_cut && !depth_cut {
        return Err("HTN plan cost overflow: unexplored decompositions exceed u64".into());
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
