//! A partial-order causal-link planner for the classical planning subset.
//!
//! The subset is the IPC 2027 fragment of PDDL 3.1 — STRIPS, action costs,
//! negative preconditions, and conditional effects (with `forall`), plus
//! disjunctive preconditions and existential quantifiers — over lifted, ground,
//! and finite-domain representations. Action costs cover the `total-cost`
//! fragment, including cost functions of an action's parameters.
//!
//! Durative/temporal features, general numeric fluents, timed initial literals,
//! preferences, constraints, and derived predicates are deferred and rejected at
//! lowering time. See the README's "Supported PDDL" section.

pub mod action;
#[cfg(test)]
mod alloc_test;
pub mod bindings;
pub mod chain;
pub mod cl_relax;
pub mod compile;
pub mod cutset;
pub mod domain;
pub mod effect;
pub mod expressions;
pub mod external;
pub mod fam_cut;
pub mod fasthash;
pub mod fdr;
mod fdr_compile;
pub mod fdr_pocl;
pub mod fdr_pruning;
pub(crate) mod ff;
pub mod flaws;
pub mod flow;
pub mod formula;
pub mod functions;
pub mod h2;
pub mod heuristics;
#[cfg(feature = "htn")]
pub mod htn;
pub(crate) mod instantiate;
pub(crate) mod joint_domains;
pub mod landmarks;
pub mod lifted_fdr;
pub mod lifted_mutex;
pub(crate) mod lmcut;
pub(crate) mod lmcut_fd;
/// The ground FDR POCL planner's LM-cut (incremental, free committed actions,
/// token landmarks); `lmcut` serves the lifted planner. Kept apart at the
/// branch merge so neither search changes; unify later.
pub(crate) mod lmcut_fdr;
pub mod lplan;
pub mod lpsas;
pub mod memory;
pub mod minimality;
mod object_set;
pub mod opgraph;
pub mod orderings;
pub mod param_domains;
pub mod params;
pub mod parser;
pub mod pddl_emit;
pub mod plan;
pub mod planning_graph;
pub mod predicates;
pub mod problem;
pub mod pruning;
pub mod rank;
pub(crate) mod repop;
pub mod requirements;
pub mod sample_ff;
pub mod sas;
pub mod search;
pub mod symmetry;
pub mod terms;
pub mod token;
pub mod types;
pub mod validate;
