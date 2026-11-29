//! Lifted finite-domain POCL planning.
//!
//! Steps are action schemas under binding constraints, as in the lifted
//! literal planner; conditions and effects are over schematic state variables
//! derived from lifted mutex groups ([`task`]), as in the ground FDR planner.
//! A writer of a possibly co-designating variable instance threatens a link
//! whenever its value may differ, so mutual exclusion is visible to threat
//! detection without e-deletion.

pub mod atoms;
pub mod binds;
pub mod dead;
pub mod flaws;
pub mod heuristic;
pub mod invariants;
pub mod lcut;
pub mod learn;
pub mod lhmax;
pub mod lterm;
pub mod memstat;
pub mod objset;
pub mod oclp;
pub mod plan;
pub mod proj;
pub mod pvec;
pub mod relaxed;
pub mod search;
pub mod seq;
pub mod task;
pub mod tlmcut;
pub mod token;
pub mod visits;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_lifted_cut;
#[cfg(test)]
mod tests_tlmcut;

pub use search::{solve, Config, Lane, Outcome, Solution, Stats};
pub use task::{LiftedTask, Unsupported};
