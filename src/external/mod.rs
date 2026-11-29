//! External Fast Downward heuristic evaluation for compiled tasks.
//!
//! Invoke the planner, parse its initial heuristic value, and cache results
//! by task and heuristic. The output parser can be tested without installing
//! Fast Downward.

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

use thiserror::Error;

/// A state-based heuristic Fast Downward can evaluate. The variant maps to the
/// FD evaluator syntax (`evaluator`) and to the name FD prints in its
/// "Initial heuristic value for <name>:" line (`fd_name`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FdHeuristic {
    /// FF heuristic (`ff()`).
    Ff,
    /// Landmark-cut (`lmcut()`).
    LmCut,
    /// h^max (`hmax()`).
    HMax,
    /// Additive heuristic (`add()`).
    HAdd,
    /// Goal-count / blind sanity heuristic (`blind()`).
    Blind,
}

impl FdHeuristic {
    /// The Fast Downward evaluator expression (e.g. `ff()`).
    pub fn evaluator(self) -> &'static str {
        match self {
            FdHeuristic::Ff => "ff()",
            FdHeuristic::LmCut => "lmcut()",
            FdHeuristic::HMax => "hmax()",
            FdHeuristic::HAdd => "add()",
            FdHeuristic::Blind => "blind()",
        }
    }

    /// The name Fast Downward prints in "Initial heuristic value for <name>:".
    pub fn fd_name(self) -> &'static str {
        match self {
            FdHeuristic::Ff => "ff",
            FdHeuristic::LmCut => "lmcut",
            FdHeuristic::HMax => "hmax",
            FdHeuristic::HAdd => "add",
            FdHeuristic::Blind => "blind",
        }
    }

    /// A short discriminant for cache keying.
    fn tag(self) -> u8 {
        match self {
            FdHeuristic::Ff => 0,
            FdHeuristic::LmCut => 1,
            FdHeuristic::HMax => 2,
            FdHeuristic::HAdd => 3,
            FdHeuristic::Blind => 4,
        }
    }
}

/// Errors from invoking Fast Downward.
#[derive(Debug, Error)]
pub enum FdError {
    /// The Fast Downward executable could not be spawned (not installed / not on
    /// `PATH` / bad `POTOROO_FD`).
    #[error("could not run Fast Downward ({path}): {source}; set POTOROO_FD to its path")]
    Spawn {
        path: String,
        #[source]
        source: std::io::Error,
    },
    /// A temp-file I/O error while preparing the PDDL inputs.
    #[error("I/O error preparing Fast Downward inputs: {0}")]
    Io(#[from] std::io::Error),
    /// Fast Downward ran but its expected heuristic/SAS+ output was unavailable.
    /// The captured process output is included for diagnosis.
    #[error("could not parse Fast Downward output:\n{output}")]
    ParseFailure { output: String },
}

/// The result of evaluating the heuristic on the compiled problem's initial
/// state. `Finite(h)` is a reachable estimate; `Infinite` means Fast Downward
/// proved the (delete-relaxed) goal unreachable from the initial state — i.e.
/// the partial plan is a dead end under this heuristic.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum HResult {
    Finite(f32),
    Infinite,
}

/// Global memoization cache, keyed by a hash of (domain, problem, heuristic).
/// Only successful results are cached (errors are transient — e.g. FD missing).
fn cache() -> &'static Mutex<HashMap<u64, HResult>> {
    static CACHE: OnceLock<Mutex<HashMap<u64, HResult>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

fn cache_key(domain_pddl: &str, problem_pddl: &str, heur: FdHeuristic) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut h = crate::fasthash::FxHasher::default();
    domain_pddl.hash(&mut h);
    0xFFu8.hash(&mut h); // separator
    problem_pddl.hash(&mut h);
    heur.tag().hash(&mut h);
    h.finish()
}

/// Looks for `rel` inside an in-repository `downward/` checkout, so a plain
/// `target/release/potoroo` invocation finds the same planner that `cargo run`
/// does via `.cargo/config.toml`. Two roots are tried: the current directory
/// (the repository root, for a run started there) and the directory two levels
/// above the executable (`target/<profile>/potoroo`, for a run started
/// anywhere else). Returns the path only when it exists, so an absent checkout
/// falls through to the `PATH` lookup.
fn in_repo_checkout(rel: &str) -> Option<String> {
    let mut roots: Vec<std::path::PathBuf> = Vec::with_capacity(2);
    roots.push(std::path::PathBuf::from("."));
    if let Ok(exe) = std::env::current_exe() {
        if let Some(target_parent) = exe
            .parent()
            .and_then(|p| p.parent())
            .and_then(|p| p.parent())
        {
            roots.push(target_parent.to_path_buf());
        }
    }
    for root in roots {
        let candidate = root.join("downward").join(rel);
        if candidate.exists() {
            return Some(resolve_program_path(&candidate.to_string_lossy()));
        }
    }
    None
}

/// The configured Fast Downward driver. Resolution order:
/// 1. `POTOROO_FD` environment variable (an explicit path to `fast-downward.py`).
/// 2. `fast-downward.py` on `PATH`.
///
/// The same argument syntax drives the source build, a GitHub-release build, and
/// the apptainer `.sif` image, so callers need not care which is configured.
pub fn fd_path() -> String {
    if let Ok(p) = std::env::var("POTOROO_FD") {
        return resolve_program_path(&p);
    }
    if let Some(p) = in_repo_checkout("fast-downward.py") {
        return p;
    }
    "fast-downward.py".to_string()
}

/// Whether a Fast Downward executable appears to be invocable. Used by tests and
/// callers to degrade gracefully when FD is not installed.
pub fn fd_available() -> bool {
    std::process::Command::new(fd_path())
        .arg("--help")
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

/// Computes the initial-state value of `heur` on the classical problem given by
/// `domain_pddl` + `problem_pddl`, by running Fast Downward. Memoized.
pub fn run_fd_heuristic(
    domain_pddl: &str,
    problem_pddl: &str,
    heur: FdHeuristic,
) -> Result<HResult, FdError> {
    let key = cache_key(domain_pddl, problem_pddl, heur);
    if let Some(v) = cache().lock().unwrap().get(&key).copied() {
        return Ok(v);
    }

    let output = invoke_fd(domain_pddl, problem_pddl, heur)?;
    let result = parse_initial_h(&output, heur).ok_or_else(|| FdError::ParseFailure {
        output: truncate(&output, 4000),
    })?;

    cache().lock().unwrap().insert(key, result);
    Ok(result)
}

/// The frozen `downward` C++ search binary (built from the submodule). Resolution
/// order: `POTOROO_DOWNWARD` env → the submodule build → `downward` on `PATH`.
pub fn downward_path() -> String {
    if let Ok(p) = std::env::var("POTOROO_DOWNWARD") {
        return resolve_program_path(&p);
    }
    for build in ["release", "debug"] {
        let rel = format!("builds/{build}/bin/downward");
        if let Some(p) = in_repo_checkout(&rel) {
            return p;
        }
    }
    "downward".to_string()
}

/// Child processes run in a temporary directory. Resolve existing local paths
/// before changing cwd, while leaving bare executable names for PATH lookup.
fn resolve_program_path(path: &str) -> String {
    std::fs::canonicalize(path)
        .map(|absolute| absolute.to_string_lossy().into_owned())
        .unwrap_or_else(|_| path.to_string())
}

/// Whether the `downward` binary appears invocable.
pub fn downward_available() -> bool {
    std::path::Path::new(&downward_path()).exists()
        || std::process::Command::new(downward_path())
            .arg("--help")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .map(|s| s.success())
            .unwrap_or(false)
}

/// A persistent `downward --h-server` process: constructs a heuristic and
/// evaluates `h(init)` on each task in-process, so there is no per-task process
/// spawn or search setup. One process is kept alive per heuristic backend.
struct HServer {
    child: std::process::Child,
    stdin: std::process::ChildStdin,
    stdout: std::io::BufReader<std::process::ChildStdout>,
}

fn h_servers() -> &'static Mutex<HashMap<u8, HServer>> {
    static S: OnceLock<Mutex<HashMap<u8, HServer>>> = OnceLock::new();
    S.get_or_init(|| Mutex::new(HashMap::new()))
}

fn spawn_h_server(heur: FdHeuristic) -> Result<HServer, FdError> {
    let path = downward_path();
    let mut child = std::process::Command::new(&path)
        .arg("--h-server")
        .arg(heur.fd_name())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
        .map_err(|source| FdError::Spawn { path, source })?;
    let stdin = child.stdin.take().expect("piped stdin");
    let stdout = std::io::BufReader::new(child.stdout.take().expect("piped stdout"));
    Ok(HServer {
        child,
        stdin,
        stdout,
    })
}

/// One request/response against a (possibly freshly spawned) server process.
fn h_server_request(server: &mut HServer, sas: &str) -> std::io::Result<HResult> {
    use std::io::{BufRead, Write};
    writeln!(server.stdin, "{}", sas.len())?;
    server.stdin.write_all(sas.as_bytes())?;
    server.stdin.flush()?;
    let mut line = String::new();
    loop {
        line.clear();
        if server.stdout.read_line(&mut line)? == 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::UnexpectedEof,
                "h-server closed",
            ));
        }
        if let Some(rest) = line.trim().strip_prefix("HRESULT ") {
            return Ok(if rest.eq_ignore_ascii_case("inf") {
                HResult::Infinite
            } else {
                HResult::Finite(rest.trim().parse::<f32>().unwrap_or(f32::INFINITY))
            });
        }
        // Otherwise an incidental FD log line: skip it.
    }
}

/// Evaluates `heur` on a SAS⁺ task's initial state via the persistent
/// `downward --h-server` process (no per-task spawn, no search). Memoized. On a
/// dead server, respawns once. Falls back to `run_downward_sas` is the caller's
/// responsibility if the server cannot be started.
pub fn run_h_server_eval(sas: &str, heur: FdHeuristic) -> Result<HResult, FdError> {
    let key = {
        use std::hash::{Hash, Hasher};
        let mut h = crate::fasthash::FxHasher::default();
        sas.hash(&mut h);
        heur.tag().hash(&mut h);
        h.finish()
    };
    if let Some(v) = cache().lock().unwrap().get(&key).copied() {
        return Ok(v);
    }

    let mut map = h_servers().lock().unwrap();
    // Up to two attempts: the first may hit a stale/dead server.
    for attempt in 0..2 {
        if let std::collections::hash_map::Entry::Vacant(e) = map.entry(heur.tag()) {
            let s = spawn_h_server(heur)?;
            e.insert(s);
        }
        let server = map.get_mut(&heur.tag()).unwrap();
        match h_server_request(server, sas) {
            Ok(v) => {
                cache().lock().unwrap().insert(key, v);
                return Ok(v);
            }
            Err(_) if attempt == 0 => {
                // Drop the dead process and retry with a fresh one.
                if let Some(mut dead) = map.remove(&heur.tag()) {
                    let _ = dead.child.kill();
                    let _ = dead.child.wait();
                }
            }
            Err(source) => {
                return Err(FdError::Spawn {
                    path: downward_path(),
                    source,
                })
            }
        }
    }
    unreachable!("h-server retry loop returns on both attempts")
}

/// Evaluate `heur` on an SAS+ task's initial state using the `downward`
/// C++ executable directly.
pub fn run_downward_sas(sas: &str, heur: FdHeuristic) -> Result<HResult, FdError> {
    use std::io::Write;
    // Memoize by a hash of (SAS⁺ text, heuristic): different search nodes can
    // re-derive structurally identical compiled tasks.
    let key = {
        use std::hash::{Hash, Hasher};
        let mut h = crate::fasthash::FxHasher::default();
        sas.hash(&mut h);
        heur.tag().hash(&mut h);
        h.finish()
    };
    if let Some(v) = cache().lock().unwrap().get(&key).copied() {
        return Ok(v);
    }

    let dir = create_unique_tmp_dir()?;
    let plan_path = dir.join("sas_plan");
    let path = downward_path();
    let search = format!("astar({})", heur.evaluator());

    let spawn = std::process::Command::new(&path)
        .arg("--internal-plan-file")
        .arg(&plan_path)
        .arg("--search")
        .arg(&search)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .current_dir(&dir)
        .spawn();

    let result = (|| {
        let mut child = spawn.map_err(|source| FdError::Spawn {
            path: path.clone(),
            source,
        })?;
        child
            .stdin
            .take()
            .expect("piped stdin")
            .write_all(sas.as_bytes())?;
        let out = child.wait_with_output()?;
        let mut captured = String::from_utf8_lossy(&out.stdout).into_owned();
        captured.push_str(&String::from_utf8_lossy(&out.stderr));
        parse_initial_h(&captured, heur).ok_or(FdError::ParseFailure {
            output: truncate(&captured, 4000),
        })
    })();
    let _ = std::fs::remove_dir_all(&dir);
    if let Ok(v) = result {
        cache().lock().unwrap().insert(key, v);
    }
    result
}

/// The interpreter used for the direct translator invocation. `POTOROO_PYTHON`
/// overrides it for a checkout whose translator needs a specific Python.
fn python_path() -> String {
    std::env::var("POTOROO_PYTHON").unwrap_or_else(|_| "python3".to_string())
}

/// The directory to put on `PYTHONPATH` so `fast_downward.translate` imports:
/// the `bin/` directory of a Fast Downward build, which holds the `downward`
/// binary and the `fast_downward/` translator package side by side. Derived
/// from [`downward_path`] so a `POTOROO_DOWNWARD` pointing at one build does
/// not pick up another build's translator. `None` when the package is absent,
/// which sends `run_fd_translate` down the driver path.
fn translate_package_dir() -> Option<std::path::PathBuf> {
    let binary = std::path::PathBuf::from(downward_path());
    let bin_dir = binary.parent()?;
    if bin_dir.join("fast_downward").join("translate").is_dir() {
        return Some(bin_dir.to_path_buf());
    }
    None
}

/// Runs only Fast Downward's translator (PDDL → SAS+) on the given problem and
/// returns the SAS+ output as a string. This exposes FD's grounder so later
/// phases (the reachability grounder / Lplan, Phase 0d/4) can consume FD's
/// grounded operators instead of the naive Rust instantiation, riding FD's
/// grounding improvements. Parsing SAS+ into our action model is a separate
/// (later) step; this is the plumbing.
pub fn run_fd_translate(domain_pddl: &str, problem_pddl: &str) -> Result<String, FdError> {
    use std::io::Write;
    let dir = create_unique_tmp_dir()?;
    let domain_path = dir.join("domain.pddl");
    let problem_path = dir.join("problem.pddl");
    let sas_path = dir.join("output.sas");
    {
        std::fs::File::create(&domain_path)?.write_all(domain_pddl.as_bytes())?;
        std::fs::File::create(&problem_path)?.write_all(problem_pddl.as_bytes())?;
    }
    // Run the translator module directly to avoid a second Python startup.
    // Share immutable grounded literals and avoid repeated cyclic-GC scans
    // in its large, short-lived object graph. The helper is embedded so the
    // installed binary needs no Python files from this repository.
    // Fall back to the driver when the module cannot be located.
    let path = fd_path();
    let direct = translate_package_dir().map(|pkg| {
        std::process::Command::new(python_path())
            .arg("-c")
            .arg(include_str!("translate.py"))
            .arg(&domain_path)
            .arg(&problem_path)
            .arg("--sas-file")
            .arg(&sas_path)
            .env("PYTHONPATH", &pkg)
            .current_dir(&dir)
            .output()
    });
    // Fall back to the driver whenever the direct call did not produce SAS⁺ —
    // a missing package, a Python that cannot import it, a future layout
    // change. The driver path is what this function always did, so a failure
    // here can only cost time, never coverage.
    let spawn = match direct {
        Some(Ok(out)) if sas_path.exists() => Ok(out),
        _ => std::process::Command::new(&path)
            .arg("--sas-file")
            .arg(&sas_path)
            .arg("--translate")
            .arg(&domain_path)
            .arg(&problem_path)
            .current_dir(&dir)
            .output(),
    };
    let result = (|| {
        let out = spawn.map_err(|source| FdError::Spawn {
            path: path.clone(),
            source,
        })?;
        if !sas_path.exists() {
            let mut captured = String::from_utf8_lossy(&out.stdout).into_owned();
            captured.push_str(&String::from_utf8_lossy(&out.stderr));
            return Err(FdError::ParseFailure {
                output: truncate(&captured, 4000),
            });
        }
        Ok(std::fs::read_to_string(&sas_path)?)
    })();
    let _ = std::fs::remove_dir_all(&dir);
    result
}

/// Writes the PDDL to a unique temp directory, runs Fast Downward there, returns
/// captured stdout+stderr. The temp directory is removed afterwards.
fn invoke_fd(domain_pddl: &str, problem_pddl: &str, heur: FdHeuristic) -> Result<String, FdError> {
    use std::io::Write;

    // Unique scratch directory, atomically claimed across concurrent processes.
    let dir = create_unique_tmp_dir()?;
    let domain_path = dir.join("domain.pddl");
    let problem_path = dir.join("problem.pddl");
    let sas_path = dir.join("output.sas");
    let plan_path = dir.join("sas_plan");
    {
        let mut f = std::fs::File::create(&domain_path)?;
        f.write_all(domain_pddl.as_bytes())?;
        let mut f = std::fs::File::create(&problem_path)?;
        f.write_all(problem_pddl.as_bytes())?;
    }

    let path = fd_path();
    // We only want h(init): A* prints "Initial heuristic value for <h>: N" before
    // expanding. A tiny bound keeps FD from running a full search on the (rare)
    // compiled instance it can solve outright; the initial-value line is emitted
    // regardless. `--sas-file`/`--plan-file` keep all artifacts inside `dir`.
    let search = format!("astar({})", heur.evaluator());
    let spawn = std::process::Command::new(&path)
        .arg("--sas-file")
        .arg(&sas_path)
        .arg("--plan-file")
        .arg(&plan_path)
        .arg(&domain_path)
        .arg(&problem_path)
        .arg("--search")
        .arg(&search)
        .current_dir(&dir)
        .output();

    let out = match spawn {
        Ok(o) => o,
        Err(source) => {
            let _ = std::fs::remove_dir_all(&dir);
            return Err(FdError::Spawn { path, source });
        }
    };

    let mut captured = String::from_utf8_lossy(&out.stdout).into_owned();
    captured.push_str(&String::from_utf8_lossy(&out.stderr));
    let _ = std::fs::remove_dir_all(&dir);
    Ok(captured)
}

/// Parses the initial heuristic value from Fast Downward output. Pure function so
/// it can be unit-tested without FD installed.
///
/// Recognises:
/// - `Initial heuristic value for <name>: <int>` → `Finite(int)`.
/// - `Initial heuristic value for <name>: infinity` → `Infinite`.
/// - A "no solution"/"unsolvable" report with no finite initial value →
///   `Infinite` (the relaxed goal is unreachable, a dead end).
///
/// The `<name>` is not strictly required to match `heur.fd_name()` (FD's printed
/// name has varied across versions), but a matching line is preferred.
pub fn parse_initial_h(output: &str, heur: FdHeuristic) -> Option<HResult> {
    const MARK: &str = "Initial heuristic value for ";
    let want = heur.fd_name();

    let mut fallback: Option<HResult> = None;
    for line in output.lines() {
        let line = line.trim();
        let Some(rest) = line.find(MARK).map(|i| &line[i + MARK.len()..]) else {
            continue;
        };
        // rest looks like "<name>: <value>"
        let Some(colon) = rest.find(':') else {
            continue;
        };
        let name = rest[..colon].trim();
        let value = rest[colon + 1..].trim();
        let parsed = parse_h_value(value)?;
        if name == want {
            return Some(parsed);
        }
        // Keep the first line as a fallback if the name didn't match exactly.
        fallback.get_or_insert(parsed);
    }
    if fallback.is_some() {
        return fallback;
    }

    // No initial-value line. If FD reported the task unsolvable, treat as a dead
    // end (infinite). Otherwise we genuinely failed to parse.
    let lower = output.to_ascii_lowercase();
    if lower.contains("search stopped without finding a solution")
        || lower.contains("completely explored state space -- no solution")
        || lower.contains("task is provably unsolvable")
        || lower.contains("unsolvable")
    {
        return Some(HResult::Infinite);
    }
    None
}

fn parse_h_value(s: &str) -> Option<HResult> {
    let s = s.trim();
    if s.eq_ignore_ascii_case("infinity") || s.eq_ignore_ascii_case("inf") {
        return Some(HResult::Infinite);
    }
    // Values are non-negative integers in FD; accept a leading integer token.
    let tok: String = s.chars().take_while(|c| c.is_ascii_digit()).collect();
    if tok.is_empty() {
        return None;
    }
    tok.parse::<f32>().ok().map(HResult::Finite)
}

fn create_unique_tmp_dir() -> std::io::Result<std::path::PathBuf> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    loop {
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("potoroo-fd-{pid}-{n}"));
        match std::fs::create_dir(&path) {
            Ok(()) => return Ok(path),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    }
}

fn truncate(s: &str, max: usize) -> String {
    if s.len() <= max {
        s.to_string()
    } else {
        let mut end = max;
        while !s.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}…(truncated)", &s[..end])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostic_truncation_preserves_utf8_boundaries() {
        assert_eq!(truncate("aéz", 2), "a…(truncated)");
        assert_eq!(truncate("é", 1), "…(truncated)");
    }

    #[test]
    fn local_program_paths_survive_a_child_working_directory_change() {
        let resolved = resolve_program_path("./Cargo.toml");
        assert!(std::path::Path::new(&resolved).is_absolute());
        assert!(std::path::Path::new(&resolved).is_file());
        assert_eq!(
            resolve_program_path("potoroo-nonexistent-executable"),
            "potoroo-nonexistent-executable"
        );
    }

    #[test]
    fn parses_matching_initial_value() {
        let out = "\
Parsing...
Initial heuristic value for ff: 12
f = 12 [1 evaluated, 0 expanded, t=0.0s]
Solution found!
";
        assert_eq!(
            parse_initial_h(out, FdHeuristic::Ff),
            Some(HResult::Finite(12.0))
        );
    }

    #[test]
    fn parses_lmcut_among_other_lines() {
        let out = "\
Initial heuristic value for lmcut: 7
New best heuristic value for lmcut: 5
";
        assert_eq!(
            parse_initial_h(out, FdHeuristic::LmCut),
            Some(HResult::Finite(7.0))
        );
    }

    #[test]
    fn parses_infinity() {
        let out = "Initial heuristic value for ff: infinity\n";
        assert_eq!(
            parse_initial_h(out, FdHeuristic::Ff),
            Some(HResult::Infinite)
        );
    }

    #[test]
    fn zero_is_finite_goal_reached() {
        let out = "Initial heuristic value for hmax: 0\n";
        assert_eq!(
            parse_initial_h(out, FdHeuristic::HMax),
            Some(HResult::Finite(0.0))
        );
    }

    #[test]
    fn unsolvable_without_value_is_infinite() {
        let out = "Building causal graph...\nCompletely explored state space -- no solution!\n";
        assert_eq!(
            parse_initial_h(out, FdHeuristic::Ff),
            Some(HResult::Infinite)
        );
    }

    #[test]
    fn unrelated_output_fails_to_parse() {
        let out = "Parsing...\nDone.\n";
        assert_eq!(parse_initial_h(out, FdHeuristic::Ff), None);
    }

    #[test]
    fn compact_translation_shares_only_immutable_literals_if_available() {
        let Some(package) = translate_package_dir() else {
            eprintln!("skipping: Fast Downward translator package not available");
            return;
        };
        let output = std::process::Command::new(python_path())
            .arg("-c")
            .arg(include_str!("translate_tests.py"))
            .arg(include_str!("translate.py"))
            .env("PYTHONPATH", package)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[test]
    fn direct_translation_preserves_sas_if_available() {
        let Some(package) = translate_package_dir() else {
            eprintln!("skipping: Fast Downward translator package not available");
            return;
        };
        // Exercise quantifiers, conditional effects, negative preconditions
        // and costs as well as the usual STRIPS input. Literal sharing and
        // collection policy must not change SAS data or operator order.
        let domain = "(define (domain gc-check) (:requirements :adl :typing :action-costs)
            (:types item) (:predicates (ready ?x - item) (done ?x - item))
            (:functions (total-cost))
            (:action finish :parameters (?x - item)
              :precondition (and (ready ?x) (not (done ?x)))
              :effect (and (not (ready ?x))
                (forall (?y - item) (when (ready ?y) (done ?y)))
                (increase (total-cost) 3))))";
        let problem = "(define (problem gc-check-p) (:domain gc-check)
            (:objects a b - item) (:init (ready a) (ready b) (= (total-cost) 0))
            (:goal (forall (?x - item) (done ?x))) (:metric minimize (total-cost)))";
        let task = assert_direct_translation_matches(&package, domain, problem);
        assert!(!task.operators.is_empty());

        let domain = "(define (domain derived-check)
            (:requirements :adl :typing :derived-predicates)
            (:types node) (:predicates (edge ?x ?y - node) (reach ?x ?y - node) (open ?x - node))
            (:derived (reach ?x ?y - node)
                (or (edge ?x ?y) (exists (?z - node) (and (edge ?x ?z) (reach ?z ?y)))))
            (:action connect :parameters (?x ?y - node)
                :precondition (and (open ?x) (not (edge ?x ?y)))
                :effect (and (edge ?x ?y) (not (open ?x)))))";
        for (init, goal) in [
            ("(open b) (edge a b)", "(reach a c)"),
            ("(open b) (edge a b)", "(reach a b)"),
            ("", "(reach a c)"),
        ] {
            let problem = format!(
                "(define (problem derived-check-p) (:domain derived-check)
                 (:objects a b c - node) (:init {init}) (:goal {goal}))"
            );
            assert_direct_translation_matches(&package, domain, &problem);
        }
    }

    fn assert_direct_translation_matches(
        package: &std::path::Path,
        domain: &str,
        problem: &str,
    ) -> crate::fdr::Task {
        let dir = create_unique_tmp_dir().unwrap();
        std::fs::write(dir.join("domain.pddl"), domain).unwrap();
        std::fs::write(dir.join("problem.pddl"), problem).unwrap();
        let output = std::process::Command::new(python_path())
            .args([
                "-m",
                "fast_downward.translate",
                "domain.pddl",
                "problem.pddl",
            ])
            .env("PYTHONPATH", package)
            .current_dir(&dir)
            .output()
            .unwrap();
        let reference = std::fs::read_to_string(dir.join("output.sas"));
        let _ = std::fs::remove_dir_all(&dir);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let reference = reference.unwrap();
        let actual = run_fd_translate(domain, problem).unwrap();
        assert_eq!(actual, reference);
        crate::fdr::Task::parse(&actual).unwrap()
    }

    #[test]
    fn name_mismatch_falls_back() {
        // Older FD might print a different name; we still recover the value.
        let out = "Initial heuristic value for h^add: 4\n";
        assert_eq!(
            parse_initial_h(out, FdHeuristic::HAdd),
            Some(HResult::Finite(4.0))
        );
    }

    /// End-to-end against the frozen Fast Downward submodule. Skips (passes) if
    /// FD is not available so the suite stays green without it.
    #[test]
    fn run_fd_on_gripper_if_available() {
        if !fd_available() {
            eprintln!("skipping: Fast Downward not available (set POTOROO_FD)");
            return;
        }
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/examples");
        let domain = std::fs::read_to_string(format!("{dir}/gripper-domain.pddl")).unwrap();
        let problem = std::fs::read_to_string(format!("{dir}/gripper-2.pddl")).unwrap();
        // FF on the unmodified gripper-2 init state is 3 (verified via the driver).
        let h = run_fd_heuristic(&domain, &problem, FdHeuristic::Ff).expect("FD run");
        assert_eq!(h, HResult::Finite(3.0));
        // Second call must hit the memoization cache and return the same value.
        let h2 = run_fd_heuristic(&domain, &problem, FdHeuristic::Ff).expect("FD run cached");
        assert_eq!(h2, HResult::Finite(3.0));
    }
}
