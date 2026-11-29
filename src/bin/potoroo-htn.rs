//! Feature-gated HTN entry point; classical CLI and search are independent.
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use clap::Parser;
use potoroo::htn::{
    pipeline, search, AStarTieBreak, Config, FlawSelection, Outcome, SearchStrategy, StopReason,
    TdgMode, UnitCyclePolicy,
};

#[derive(Parser)]
#[command(
    name = "potoroo-htn",
    version,
    about = "Strict HTN planning by decomposition and causal-link refinement"
)]
struct Cli {
    /// HDDL domain and problem; one file with --lifted or --grounded.
    #[arg(required = true, num_args = 1..=2, value_name = "INPUT")]
    files: Vec<PathBuf>,
    /// Read grounded PANDA .sas directly (not Fast Downward SAS+).
    #[arg(long, conflicts_with = "lifted")]
    grounded: bool,
    /// Ground a parser-produced lifted .htn with pandaPIgrounder.
    #[arg(long)]
    lifted: bool,
    /// HDDL parser executable (default POTOROO_HTN_PARSER or pandaPIparser).
    #[arg(long)]
    parser: Option<PathBuf>,
    /// Grounder executable (default POTOROO_HTN_GROUNDER or pandaPIgrounder).
    #[arg(long)]
    grounder: Option<PathBuf>,
    /// Makespan durations: unit (default), or explicit frontend provenance.
    #[arg(long, value_enum, default_value = "unit")]
    durations: potoroo::htn::input::DurationMode,
    /// Queue policy; makespan uses critical-path TDG.
    #[arg(long, value_enum, default_value = "bfs")]
    search: SearchStrategy,
    /// Flaw policy; systematic commits support subtrees and uses last-achiever links.
    #[arg(long, value_enum, default_value_t = FlawSelection::default())]
    flaws: FlawSelection,
    /// TDG evaluation; recompute eagerly or lazily after decomposition choices.
    #[arg(long, value_enum, default_value_t = TdgMode::default())]
    tdg: TdgMode,
    /// Tie policy for astar/makespan; makespan supports fifo and modification.
    #[arg(long, value_enum, default_value_t = AStarTieBreak::default())]
    astar_tie: AStarTieBreak,
    /// Prune unary decomposition round trips while preserving primitive plans.
    #[arg(long, value_enum, default_value_t = UnitCyclePolicy::default())]
    unit_cycles: UnitCyclePolicy,
    /// Strengthen TDG costs using achievers of open conditions and support focus.
    #[arg(long)]
    support_bound: bool,
    /// Add lazy h_max precondition costs, sharing TDG reachability when possible.
    #[arg(long)]
    relaxed_bound: bool,
    /// Makespan only: save frontier memory by recreating children when expanded.
    #[arg(long)]
    defer_makespan_frontier: bool,
    /// Makespan only: lower-bound causal support arrival and its ordered tail.
    #[arg(long)]
    causal_makespan_bound: bool,
    /// Makespan only: prune missing support without computing causal timings.
    #[arg(long)]
    prune_missing_support: bool,
    /// Maximum live frontier entries; resource stops exit with status 2.
    #[arg(long)]
    frontier_limit: Option<usize>,
    /// Soft Linux process RSS budget in MiB, sampled during HTN search.
    #[arg(long)]
    memory_limit_mib: Option<u64>,
    /// Generated-node limit, including the initial node.
    #[arg(short = 'l', long)]
    limit: Option<usize>,
    /// Optional refinement-depth bound; reaching it is not unsolvability.
    #[arg(long)]
    max_depth: Option<usize>,
    /// Wall seconds for parsing, grounding and search.
    #[arg(long, value_parser = seconds)]
    time_limit: Option<Duration>,
}

fn seconds(value: &str) -> Result<Duration, String> {
    let seconds = value
        .parse::<f64>()
        .map_err(|_| "expected nonnegative seconds")?;
    Duration::try_from_secs_f64(seconds)
        .map_err(|_| "time limit must be finite, nonnegative and representable".into())
}

fn main() -> ExitCode {
    match run(Cli::parse()) {
        Ok(code) => code,
        Err(error) => {
            eprintln!("potoroo-htn: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run(cli: Cli) -> Result<ExitCode, String> {
    let start = Instant::now();
    let deadline = cli
        .time_limit
        .map(|duration| start.checked_add(duration).ok_or("time limit is too large"))
        .transpose()?;
    let input = if cli.grounded || cli.lifted {
        if cli.files.len() != 1 {
            return Err("--grounded/--lifted requires exactly one input file".into());
        }
        if cli.grounded {
            pipeline::Input::Grounded(&cli.files[0])
        } else {
            pipeline::Input::Lifted(&cli.files[0])
        }
    } else {
        if cli.files.len() != 2 {
            return Err("expected HDDL domain and problem, or --grounded/--lifted FILE".into());
        }
        pipeline::Input::Hddl {
            domain: &cli.files[0],
            problem: &cli.files[1],
        }
    };
    let defaults = pipeline::Tools::default();
    let tools = pipeline::Tools {
        parser: cli.parser.unwrap_or(defaults.parser),
        grounder: cli.grounder.unwrap_or(defaults.grounder),
    };
    let problem = match pipeline::load_with_durations(input, &tools, deadline, cli.durations) {
        Ok(problem) => problem,
        Err(pipeline::Error::Deadline) => {
            println!("no plan: time limit reached");
            return Ok(ExitCode::from(2));
        }
        Err(error) => return Err(error.to_string()),
    };
    let result = search(
        &problem,
        &Config {
            node_limit: cli.limit,
            max_depth: cli.max_depth,
            deadline,
            strategy: cli.search,
            flaws: cli.flaws,
            tdg: cli.tdg,
            astar_tie: cli.astar_tie,
            unit_cycles: cli.unit_cycles,
            support_bound: cli.support_bound,
            relaxed_bound: cli.relaxed_bound,
            defer_makespan_frontier: cli.defer_makespan_frontier,
            causal_makespan_bound: cli.causal_makespan_bound,
            prune_missing_support: cli.prune_missing_support,
            frontier_limit: cli.frontier_limit,
            memory_limit_mib: cli.memory_limit_mib,
        },
    )?;
    eprintln!("HTN: generated={} expanded={} decompositions={} links={} threat_orderings={} max_queued={} support_decompositions={} tdg_pruned={} cost_bound_pruned={} tdg_recomputed={} tdg_requeued={} tdg_cache_hits={} equal_f_expanded={} max_f_plateau={} unit_cycles_pruned={} support_evaluated={} support_tables={} support_cache_hits={} support_pruned={} relaxed_evaluated={} relaxed_cache_hits={} relaxed_shared={} relaxed_requeued={} relaxed_pruned={} elapsed={:.3}s",
        result.stats.generated, result.stats.expanded, result.stats.decompositions,
        result.stats.causal_links, result.stats.threat_orderings, result.stats.max_queued,
        result.stats.support_decompositions, result.stats.tdg_pruned, result.stats.cost_bound_pruned,
        result.stats.tdg_recomputed, result.stats.tdg_requeued, result.stats.tdg_cache_hits,
        result.stats.equal_f_expanded, result.stats.max_f_plateau,
        result.stats.unit_cycles_pruned,
        result.stats.support_evaluated, result.stats.support_tables,
        result.stats.support_cache_hits, result.stats.support_pruned,
        result.stats.relaxed_evaluated, result.stats.relaxed_cache_hits,
        result.stats.relaxed_shared, result.stats.relaxed_requeued, result.stats.relaxed_pruned,
        start.elapsed().as_secs_f64());
    eprintln!("HTN: missing_support_evaluated={} missing_support_pruned={} loaded_rss_kib={} preprocess_rss_kib={} peak_rss_kib={}",
        result.stats.missing_support_evaluated, result.stats.missing_support_pruned,
        result.stats.loaded_rss_kib, result.stats.preprocess_rss_kib, result.stats.peak_rss_kib);
    if cli.causal_makespan_bound {
        eprintln!(
            "HTN: causal_makespan_evaluated={} causal_makespan_raised={} causal_makespan_pruned={}",
            result.stats.causal_makespan_evaluated,
            result.stats.causal_makespan_raised,
            result.stats.causal_makespan_pruned,
        );
    }
    match result.outcome {
        Outcome::Solved(solution) => {
            print!("{}", solution.certificate.to_panda(&problem)?);
            if let Some(schedule) = &solution.schedule {
                eprintln!(
                    "HTN: makespan={} makespan_optimal={} duration={} semantics=pocl causal_support=ordinary",
                    schedule.makespan, schedule.optimal, if problem.has_duration_metadata() { "frontend" } else { "unit" }
                );
                for &(a, b) in &schedule.orderings {
                    eprintln!("HTN order: {a} < {b}");
                }
                for link in &schedule.links {
                    eprintln!(
                        "HTN link: {} --{}--> {}",
                        link.producer, link.fact, link.consumer
                    );
                }
                let mut starts = schedule.starts.clone();
                starts.sort_by_key(|&(id, start)| (start, id));
                for (id, start) in starts {
                    let task = solution
                        .certificate
                        .steps
                        .iter()
                        .find(|s| s.id == id)
                        .unwrap()
                        .task;
                    eprintln!(
                        "HTN schedule: occurrence={id} start={start} duration={}",
                        problem.duration(task)
                    );
                }
            }
            eprintln!(
                "HTN: primitive_occurrences={} cost={} refinement_depth={} cost_optimal={}",
                solution.certificate.steps.len(),
                solution.cost,
                solution.plan.refinement_depth(),
                solution.cost_optimal
            );
            Ok(ExitCode::SUCCESS)
        }
        Outcome::NoSolution => {
            println!("no plan: search exhausted");
            Ok(ExitCode::SUCCESS)
        }
        Outcome::Stopped(reason) => {
            let reason = match reason {
                StopReason::NodeLimit => "node limit",
                StopReason::DepthLimit => "refinement depth limit",
                StopReason::Deadline => "time limit",
                StopReason::FrontierLimit => "frontier limit",
                StopReason::MemoryLimit => "memory limit",
            };
            println!("no plan: {reason} reached");
            Ok(ExitCode::from(2))
        }
    }
}
