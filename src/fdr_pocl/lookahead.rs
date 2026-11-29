//! Free-task lookahead bound (`POTOROO_LOOKAHEAD=N`, off by default;
//! heuristic-gap study, `docs/heuristic-gap.md`).
//!
//! For a partial plan whose committed steps use the operator set `S`, the
//! *free task* `Π_S` is the original task with every operator of `S` at cost
//! 0. A linearised completion of the plan is a plan of `Π_S` whose cost is at
//! most the cost of the steps the completion adds (committed steps are free,
//! a new step costs at most its own cost), so `opt(Π_S)` is a lower bound on
//! the plan's remaining cost. `LMCUTR` is LM-cut on (the delete relaxation of)
//! `Π_S` toward the open conditions; this bound keeps the deletes.
//!
//! It runs A* on `Π_S` from the initial state with LM-cut (committed
//! operators free) until it has evaluated `N` states, with re-opening.
//! It runs when a plan is popped (A* only); a plan whose bound exceeds its
//! f goes back to the queue with the larger f, and path-max passes the
//! raised f on to its children. At any point
//! some state on an optimal path of `Π_S` is open with its optimal g (the
//! standard A* lemma; it needs re-opening when h is inconsistent), so the
//! smallest f on the open list is at most `opt(Π_S)`: that is the bound.
//! A goal popped first gives `opt(Π_S)` exactly; an exhausted open list means
//! `Π_S` (hence the task) is unsolvable. Results are cached by `S`.

use std::cell::RefCell;
use std::collections::{BinaryHeap, HashMap};

use super::*;

pub(super) struct Lookahead {
    budget: usize,
    /// Per operator: preconditions and effects as (variable, value).
    pre: Vec<Vec<(usize, usize)>>,
    eff: Vec<Vec<(usize, usize)>>,
    cost: Vec<u32>,
    goals: Vec<Fact>,
    /// S -> (bound, final): final when the search ended exact, exhausted
    /// or at its budget, so that a larger target cannot do better.
    cache: RefCell<HashMap<Vec<u32>, (u32, bool)>>,
    pub(super) stats: RefCell<LookaheadStats>,
}

#[derive(Default, Debug)]
pub(super) struct LookaheadStats {
    pub(super) calls: usize,
    pub(super) misses: usize,
    pub(super) expansions: usize,
    pub(super) raised: usize,
    pub(super) exact: usize,
    pub(super) micros: u128,
}

impl Lookahead {
    /// `None` unless `POTOROO_LOOKAHEAD=N` (N > 0) and the task has no
    /// axioms and no conditional effects.
    pub(super) fn from_env(task: &Task) -> Option<Lookahead> {
        let budget: usize = std::env::var("POTOROO_LOOKAHEAD").ok()?.parse().ok()?;
        Self::new(task, budget)
    }

    pub(super) fn new(task: &Task, budget: usize) -> Option<Lookahead> {
        if budget == 0
            || !task.axioms.is_empty()
            || task
                .operators
                .iter()
                .any(|o| o.effects.iter().any(|e| !e.conditions.is_empty()))
        {
            return None;
        }
        let pre = task
            .operators
            .iter()
            .map(|o| {
                o.preconditions()
                    .into_iter()
                    .map(|f| (f.variable, f.value))
                    .collect()
            })
            .collect();
        let eff = task
            .operators
            .iter()
            .map(|o| o.effects.iter().map(|e| (e.variable, e.post)).collect())
            .collect();
        let cost = task.operators.iter().map(|o| o.cost as u32).collect();
        Some(Lookahead {
            budget,
            pre,
            eff,
            cost,
            goals: task.goals.clone(),
            cache: RefCell::new(HashMap::new()),
            stats: RefCell::new(LookaheadStats::default()),
        })
    }

    /// A lower bound on `opt(Π_S)` for the committed operator set `free`
    /// (any order, repeats allowed); `None` when `Π_S` is unsolvable. The
    /// search stops early once the bound exceeds `target`.
    pub(super) fn bound(
        &self,
        task: &Task,
        lmcut: &crate::lmcut_fdr::FdrLmCut,
        free: &[usize],
        target: u32,
    ) -> Option<u32> {
        let mut key: Vec<u32> = free.iter().map(|&o| o as u32).collect();
        key.sort_unstable();
        key.dedup();
        self.stats.borrow_mut().calls += 1;
        if let Some(&(v, fin)) = self.cache.borrow().get(&key) {
            if fin || v > target {
                return (v != u32::MAX).then_some(v);
            }
        }
        let start = std::time::Instant::now();
        let free: Vec<usize> = key.iter().map(|&o| o as usize).collect();
        let mut is_free = vec![false; self.cost.len()];
        for &o in &free {
            is_free[o] = true;
        }
        let (value, expansions, fin, exact) = self.search(task, lmcut, &free, &is_free, target);
        let mut stats = self.stats.borrow_mut();
        stats.misses += 1;
        stats.expansions += expansions;
        stats.exact += usize::from(exact);
        stats.micros += start.elapsed().as_micros();
        self.cache
            .borrow_mut()
            .insert(key, (value.unwrap_or(u32::MAX), fin));
        value
    }

    fn search(
        &self,
        task: &Task,
        lmcut: &crate::lmcut_fdr::FdrLmCut,
        free: &[usize],
        is_free: &[bool],
        target: u32,
    ) -> (Option<u32>, usize, bool, bool) {
        let h = |state: &[usize]| lmcut.evaluate_state(state, free, &self.goals);
        let is_goal = |state: &[usize]| self.goals.iter().all(|g| state[g.variable] == g.value);
        let initial: Vec<usize> = task.initial.clone();
        let Some(h0) = h(&initial) else {
            return (None, 0, true, true);
        };
        // States are interned; the heap holds (Reverse(f), g, index).
        let mut states: Vec<Vec<usize>> = vec![initial.clone()];
        let mut index: HashMap<Vec<usize>, usize> = HashMap::new();
        index.insert(initial, 0);
        let mut best_g: Vec<u32> = vec![0];
        let mut hval: Vec<u32> = vec![h0];
        let mut open: BinaryHeap<(std::cmp::Reverse<u32>, u32, usize)> = BinaryHeap::new();
        open.push((std::cmp::Reverse(h0), 0, 0));
        let mut expansions = 0usize;
        let mut evaluations = 1usize;
        while let Some(&(std::cmp::Reverse(f), g, i)) = open.peek() {
            if g != best_g[i] {
                open.pop();
                continue;
            }
            if is_goal(&states[i]) {
                return (Some(g), expansions, true, true);
            }
            if evaluations >= self.budget {
                return (Some(f), expansions, true, false);
            }
            if f > target {
                return (Some(f), expansions, false, false);
            }
            open.pop();
            expansions += 1;
            let state = states[i].clone();
            for (o, pre) in self.pre.iter().enumerate() {
                if !pre.iter().all(|&(v, x)| state[v] == x) {
                    continue;
                }
                let mut next = state.clone();
                for &(v, x) in &self.eff[o] {
                    next[v] = x;
                }
                if next == state {
                    continue;
                }
                let ng = g + if is_free[o] { 0 } else { self.cost[o] };
                let j = match index.get(&next) {
                    Some(&j) => {
                        if ng >= best_g[j] {
                            continue;
                        }
                        best_g[j] = ng;
                        j
                    }
                    None => {
                        evaluations += 1;
                        let Some(hn) = h(&next) else { continue };
                        let j = states.len();
                        states.push(next.clone());
                        index.insert(next, j);
                        best_g.push(ng);
                        hval.push(hn);
                        j
                    }
                };
                open.push((std::cmp::Reverse(ng + hval[j]), ng, j));
            }
        }
        (None, expansions, true, true)
    }
}

impl Drop for Lookahead {
    fn drop(&mut self) {
        if cfg!(test) {
            return;
        }
        let s = self.stats.borrow();
        eprintln!(
            "lookahead: budget {} calls {} searches {} expansions {} exact {} raised {} time {} ms",
            self.budget,
            s.calls,
            s.misses,
            s.expansions,
            s.exact,
            s.raised,
            s.micros / 1000
        );
    }
}

#[cfg(test)]
#[path = "lookahead_tests.rs"]
mod tests;
