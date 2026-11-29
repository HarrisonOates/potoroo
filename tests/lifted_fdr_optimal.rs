//! Optimal lifted FDR search returns the costs Fast Downward's
//! `astar(lmcut())` does.
//!
//! Reference costs are in `investigation/lifted-fdr-tlmcut/fd-costs.tsv`
//! (written by `fd_costs.sh` next to it). The benchmarks are outside the
//! repository, so the test is ignored by default and skips itself when they
//! are absent:
//!
//! ```text
//! cargo test --release --test lifted_fdr_optimal -- --ignored --nocapture
//! ```
//!
//! `POTOROO_OPTIMAL_SUITE` overrides the benchmark directory,
//! `POTOROO_OPTIMAL_SECS` the per-task limit (default 20) and
//! `POTOROO_OPTIMAL_LANES` the comma-separated lanes, each run alone
//! (default `ZLIFO@TLMCUT,MW-Loc@TLMCUT,ZLIFO@LMCUT`).

use std::path::PathBuf;
use std::time::Duration;

use potoroo::lifted_fdr::search::Audit;
use potoroo::lifted_fdr::{solve, Config, Lane, Outcome};
use potoroo::parser::{lower_domain, lower_problem, read_pddl, ParsedUnit};

fn suite() -> PathBuf {
    match std::env::var_os("POTOROO_OPTIMAL_SUITE") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(std::env::var_os("HOME").unwrap_or_default())
            .join("Documents/Github/autoscale-unitcost/optimal"),
    }
}

#[test]
#[ignore]
fn costs_agree_with_fast_downward() {
    let suite = suite();
    if !suite.is_dir() {
        eprintln!("skipped: no benchmarks at {}", suite.display());
        return;
    }
    let reference = std::fs::read_to_string("investigation/lifted-fdr-tlmcut/fd-costs.tsv")
        .expect("fd-costs.tsv");
    let seconds: u64 = std::env::var("POTOROO_OPTIMAL_SECS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20);
    let lanes = std::env::var("POTOROO_OPTIMAL_LANES")
        .unwrap_or_else(|_| "ZLIFO@TLMCUT,MW-Loc@TLMCUT,ZLIFO@LMCUT".into());
    let mut mismatches = Vec::new();
    for lane in lanes.split(',') {
        let (mut agreed, mut unsolved, mut unsupported) = (0, 0, 0);
        for line in reference.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            let [domain_name, problem_name, cost] = fields[..] else {
                panic!("bad line `{line}`")
            };
            let expected: usize = cost.parse().expect("a cost");
            let dir = suite.join(domain_name);
            let own = dir.join(format!("domain-{problem_name}.pddl"));
            let domain_path = if own.exists() {
                own
            } else {
                dir.join("domain.pddl")
            };
            let lowered = (|| {
                let domain = match read_pddl(&std::fs::read_to_string(&domain_path).ok()?).ok()? {
                    ParsedUnit::Domain(d) => lower_domain(&d).ok()?,
                    _ => return None,
                };
                let source =
                    std::fs::read_to_string(dir.join(format!("{problem_name}.pddl"))).ok()?;
                let problem = match read_pddl(&source).ok()? {
                    ParsedUnit::Problem(p) => lower_problem(&p, &domain).ok()?,
                    _ => return None,
                };
                Some((domain, problem))
            })();
            let Some((domain, problem)) = lowered else {
                unsupported += 1;
                continue;
            };
            let config = Config {
                lanes: vec![Lane::parse(lane).expect("a lane")],
                time_limit: Some(Duration::from_secs(seconds)),
                audit: Audit::Lane,
                ..Config::default()
            };
            match solve(&domain, &problem, &config) {
                Err(_) => unsupported += 1,
                Ok((Outcome::Solved(solution), stats)) => {
                    assert!(stats.cost_optimal);
                    if solution.cost == expected {
                        agreed += 1;
                    } else {
                        mismatches.push(format!(
                            "{lane} {domain_name}/{problem_name}: cost {} but Fast Downward found {expected}",
                            solution.cost
                        ));
                    }
                }
                Ok((Outcome::NoSolution, _)) => {
                    mismatches.push(format!("{lane} {domain_name}/{problem_name}: no solution, Fast Downward found {expected}"));
                }
                Ok((Outcome::LimitReached, _)) => unsolved += 1,
            }
        }
        eprintln!(
            "{lane}: {agreed} agree, {unsolved} unsolved in {seconds} s, {unsupported} unsupported"
        );
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}
