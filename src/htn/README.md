# HTN planner

Build the separate CLI with `cargo build --release --features htn --bin potoroo-htn`.
The classical planner's CLI and search are independent of this feature.

```sh
# PANDA parser and grounder on PATH, or configured below:
target/release/potoroo-htn domain.hddl problem.hddl --search astar

# Native grounded PANDA format, not Fast Downward SAS+:
target/release/potoroo-htn --grounded problem.sas --search makespan \
  --flaws focused --astar-tie modification --defer-makespan-frontier \
  --prune-missing-support --frontier-limit 200000 --memory-limit-mib 480 \
  --time-limit 60
```

HDDL input takes two paths. `--lifted FILE` accepts a parser-produced `.htn`;
`--grounded FILE` needs no external tools. Set `POTOROO_HTN_PARSER` and
`POTOROO_HTN_GROUNDER`, or pass `--parser` and `--grounder`. Grounding preserves
the task hierarchy with `--no-abstract-expansion` and explicit input deletes.
Native conditional effects and unsupported invariant sections are rejected.

The PANDA decomposition certificate goes to stdout. Statistics, causal links,
ordering edges and occurrence start times go to stderr. Exit status 0 means a
validated plan or exhausted search; status 2 means a resource/depth/time limit,
and status 1 means an input, frontend or internal validation error. A stopped
search never claims unsolvability.

## Objectives and guidance

`--search bfs` is breadth-first refinement search. `astar` minimizes primitive
action cost; `gbfs` is satisficing. `makespan` minimizes the earliest schedule of
a protected partial-order causal-link plan. Its critical-path TDG retains method
orderings and chooses the minimum span among productive decompositions.

Makespan uses ordinary causal support and delete threats, with no Graphplan
interference rule. Independent occurrences can overlap, including redundant
achievers. Every ordering requires predecessor end <= successor start. The
ordering graph remains strictly acyclic, even when both events have zero
duration. The validator independently checks inherited method order, protected
support, acyclicity and earliest start times. A sequential linearization retains
causal order when timestamps tie.

`--durations unit` is the default: every grounded primitive takes one unit,
including zero-cost actions and compiler-generated guards. `--durations frontend`
requires the explicit metadata described below. Action costs never determine
durations. Optimality is relative to the loaded grounded model and selected
duration interpretation. A depth cutoff removes the optimality guarantee;
infinite recursive plateaus can still prevent termination.

Makespan accepts static TDG evaluation and `fifo` or `modification` ties.
`--support-bound`, `--relaxed-bound`, non-static `--tdg` modes and `larger-g` ties
belong to action-cost search and are rejected for makespan. `systematic` flaw
selection maps to `interleaved` in makespan search because last-achiever links
can exclude optimal concurrent schedules. Use `--flaws focused` to retain
subtree support commitments with ordinary delete threats.

Two opt-in support improvements can be measured independently:

- `--prune-missing-support` rejects a partial plan when an open condition has no
  eligible current or future supporter. It short-circuits on the first candidate
  and builds no timing arrays. It shares eligibility with refinement, including
  self-support exclusion, incompatible ordering and the selected support focus.
- `--causal-makespan-bound` includes that pruning and additionally computes the
  minimum possible support arrival plus the consumer's mandatory ordered tail.
  It takes a maximum across opens, allowing shared support. Future descendants
  use the minimum primitive duration (zero when explicit auxiliaries exist).
  This is a single structural pass, not a causal fixed point.

Both flags require makespan search. `missing_support_*` counters measure the
cheap check; `causal_makespan_evaluated/raised` measure timing work. The legacy
`causal_makespan_pruned` includes early missing-support prunes when that flag is on.

## Resource controls and profiling

`--limit N` caps generated nodes and `--frontier-limit N` caps live queue entries.
The latter is checked before insertion, for every HTN queue policy. `--max-depth`
limits refinement depth. `--time-limit` covers parsing, grounding and search.

`--memory-limit-mib N` is a Linux process RSS budget during search, including the
already-loaded model. It checks between preprocessing stages and at refinement
boundaries, at most every 10 ms. It is a soft budget: individual allocations and
external parser/grounder processes are not capped. A native memory stop prints
statistics and exits with status 2. An unsupported RSS interface is an error if
the memory budget was requested. RSS counters are zero if unavailable without a
budget. `loaded_rss_kib`, `preprocess_rss_kib` and `peak_rss_kib` distinguish model
loading, preprocessing and sampled search retention; the last two are observed
high-water marks, not allocator accounting.

`--defer-makespan-frontier` stores a materialized parent and one refinement,
replaying that refinement when the child is expanded. Priorities and payloads
share one heap. Input parsing streams line references instead of retaining a
second table for all lines.

Set `POTOROO_HTN_PROFILE=1` for stage times and a frontier census at search exit.
The census deduplicates retained plans, ordering objects and persistent task,
open-condition, link and decomposition-history cells. It reports heap capacity
and history-child vector capacity in bytes. Ordering slots are **logical counts**:
shared matrix rows are opaque to HTN, so these are not allocated-byte estimates.
The census covers objects referenced by queued entries, including their deferred
parents, and itself allocates temporary sets. The current expansion and global
preprocessing tables are outside that census; RSS includes them. Retired compound
rows still preserve inherited order closure. No shared ordering-engine change or
row compaction is assumed by these improvements.

## Explicit frontend durations

The pinned PANDA patches in `scripts/htn/` export provenance where primitives are
created. Source action variants are `action`; compiled method tests are
`method-guard`; an empty-method no-op inserted by the grounder is `bookkeeping`.
Grounding carries the schema provenance to each emitted primitive ID, including
multiple output instances. No duration decision inspects a name prefix or cost.

The normal positional formats are unchanged: annotations are comments. A lifted
`.htn` uses `#potoroo-durations-v1 COUNT` and `#potoroo-duration ID KIND`. The
corresponding grounded `.sas` contains:

```text
; potoroo-durations-v1 3
; potoroo-duration 0 action
; potoroo-duration 1 method-guard
; potoroo-duration 2 bookkeeping
```

With `--durations frontend`, `action` takes one unit; `method-guard` and
`bookkeeping` take zero. Every primitive needs exactly one valid entry. Missing,
duplicate, out-of-range, unknown or unsupported entries are errors. Unit mode
ignores these comments and preserves historical behavior. For library-created
models, `Problem::with_primitive_kinds` supplies the same complete metadata.

The supported frontend path is the default PANDA action compilation with the
pipeline's existing grounding flags. Optional linear/disjunctive compilation and
aggregated actions can create primitives whose timing has not been established;
the exporter leaves these `unsupported`, and frontend timing refuses them. This
avoids claiming source-level makespan equivalence for arbitrary compiler passes.
PANDA still verifies the sequential decomposition certificate; Potoroo separately
verifies its weighted partial-order schedule.

Build the exact tools used by CI on Linux (g++, make, bison, flex, gengetopt,
unzip and patch are required):

```sh
git clone https://github.com/panda-planner-dev/pandaPIparser.git target/panda-parser
git -C target/panda-parser checkout 88c0995c72c5ce2685e9546ec153a3545977ed81
git clone https://github.com/panda-planner-dev/pandaPIgrounder.git target/panda-grounder
git -C target/panda-grounder checkout b04ff7bcca710ae80a1ce73b8c027f0224565afc
git -C target/panda-grounder submodule update --init --recursive
python3 scripts/htn/build_panda.py target/panda-parser target/panda-grounder
export POTOROO_HTN_PARSER="$PWD/target/panda-parser/pandaPIparser"
export POTOROO_HTN_GROUNDER="$PWD/target/panda-grounder/pandaPIgrounder"
target/release/potoroo-htn examples/htn/guards-domain.hddl \
  examples/htn/guards-problem.hddl --search makespan --durations frontend
POTOROO_HTN_REQUIRE_EXTERNAL=1 cargo test --features htn --test htn_pipeline
```

The build script verifies both source revisions and applies only the HTN metadata
patches (plus the grounder's missing `<algorithm>` include). Submodule revisions
are pinned by their parents. The separate `HTN integration` workflow builds this
pair and requires real HDDL parsing, grounding, search and PANDA certificate
verification for cost and makespan objectives, including explicit guard timing.
`POTOROO_HTN_REQUIRE_EXTERNAL=1` makes missing tool paths a test failure. Local
runs without that setting may skip external tests.
