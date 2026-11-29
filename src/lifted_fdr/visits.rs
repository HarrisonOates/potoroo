//! Visit bound over committed readers (`POTOROO_LFDR_VISITS=1`, off by
//! default).
//!
//! Take a ground variable instance X (one FDR variable with its invariant
//! arguments). Every committed step whose condition on X resolves to a
//! ground value v *reads* X at v: when it runs, X = v. Linearise any
//! completion and cut X's value history into *blocks*, maximal runs of one
//! value. The first block holds the initial value v0; consecutive blocks
//! differ, so each block after the first needs its own write of X, and a
//! step writes an instance at most once. Hence the writes of X in the
//! completion are at least (blocks − 1).
//!
//! Lower bound on blocks. Let G be the graph on the values committed steps
//! read, with u → v when some reader of u is necessarily before some reader
//! of v (the plan's ordering closure). Every read value needs a block, so
//! blocks ≥ 1 + (distinct read values other than v0). More:
//!
//! * v0 needs a second block if some reader of v0 is necessarily after a
//!   reader of another value (it cannot run in the initial block, which
//!   precedes every other block);
//! * the values that get exactly one block, other than v0, induce an acyclic
//!   subgraph of G (one block per value orders all their readers by block),
//!   so the values with two or more blocks contain a feedback vertex set of
//!   G − v0, at least as large as any set of vertex-disjoint cycles there.
//!
//! The goal value of X, if any, counts as a reader after every step.
//!
//! The completion's writes of X are committed steps or new steps. Every
//! committed step that may assign X (whatever its bindings) is subtracted, so
//! the remainder is a lower bound on the new steps that write X, each costing
//! at least the cheapest schema assigning X's variable. For a variable no
//! schema assigns twice, a new step writes at most one of its instances, so
//! the remainders of its instances add up; across variables the bound is the
//! maximum. Readers whose value or instance is not ground are ignored, which
//! only drops vertices and edges.
//!
//! Why: in miconic every board and depart step reads `lift-at`. LM-cut with
//! committed effects free and reusable, and net change, see only the floors
//! to reach; neither sees that board-before-depart orderings force a floor
//! (or the start floor) to be visited twice. Miconic p03 needs 9 moves for 8
//! floors because of the cycle f3 → f5 → f4 → f3 (p5, p6, p8); p05 needs 12
//! for 11 because p2 goes f9 → f0, the start floor. The optimal cost was one
//! unit above every f the search had reached.

use std::cell::Cell;

use super::binds::Resolved;
use super::plan::{Ctx, Plan, GOAL_ID};
use super::task::{LFact, LValue};
use crate::fasthash::FastMap;
use crate::orderings::StepTime;
use crate::terms::{Object, Term};

type Inst = (u32, Vec<Object>);
type GValue = Option<(u16, Vec<Object>)>;

/// Most read values per instance for the cycle bound (larger graphs use
/// the distinct-value count and the start-floor revisit only).
const MAX_VALUES: usize = 64;
/// Most vertex subsets tried by the exact feedback-vertex-set search.
const FVS_BUDGET: usize = 20_000;

pub struct Visits {
    /// Per variable: cheapest schema cost assigning it, and whether no
    /// schema assigns it twice. `None` when no schema assigns it.
    vars: Vec<Option<(u32, bool)>>,
    /// Match committed writers to the blocks they may enter
    /// (`POTOROO_LFDR_VISITS=2`) instead of subtracting them all.
    matching: bool,
    pub raised: Cell<usize>,
    pub evaluations: Cell<usize>,
    pub time: Cell<std::time::Duration>,
}

fn ground_value(value: &LValue, term_of: &impl Fn(Term) -> Option<Object>) -> Option<GValue> {
    match value {
        LValue::None => Some(None),
        LValue::Part { part, args } => Some(Some((
            *part,
            args.iter()
                .map(|t| term_of(*t))
                .collect::<Option<Vec<_>>>()?,
        ))),
    }
}

fn ground_inst(fact: &LFact, term_of: &impl Fn(Term) -> Option<Object>) -> Option<Inst> {
    Some((
        fact.var,
        fact.inv
            .iter()
            .map(|t| term_of(*t))
            .collect::<Option<Vec<_>>>()?,
    ))
}

impl Visits {
    pub fn new(ctx: &Ctx) -> Self {
        Self::with_matching(
            ctx,
            std::env::var("POTOROO_LFDR_VISITS").is_ok_and(|v| v == "2"),
        )
    }

    pub fn with_matching(ctx: &Ctx, matching: bool) -> Self {
        let task = ctx.task;
        let vars = (0..task.vars.len() as u32)
            .map(|v| {
                let cheapest = task
                    .schemas
                    .iter()
                    .filter(|s| s.assigns.iter().any(|a| a.fact.var == v))
                    .map(|s| s.cost as u32)
                    .min()?;
                let once = task
                    .schemas
                    .iter()
                    .all(|s| s.assigns.iter().filter(|a| a.fact.var == v).count() <= 1);
                Some((cheapest, once))
            })
            .collect();
        Visits {
            vars,
            matching,
            raised: Cell::new(0),
            evaluations: Cell::new(0),
            time: Cell::new(Default::default()),
        }
    }

    /// A lower bound on the cost of the new steps of any completion of
    /// `plan`.
    pub fn bound(&self, ctx: &Ctx, plan: &Plan) -> f32 {
        let started = std::time::Instant::now();
        self.evaluations.set(self.evaluations.get() + 1);
        let b = &plan.bindings;
        let n = plan.num_steps();
        // Readers per ground instance: (step, value); the goal is GOAL_ID.
        let mut readers: FastMap<Inst, Vec<(usize, GValue)>> = Default::default();
        for s in 1..=n {
            let schema = ctx.schema_of(plan, s);
            let term_of = |t: Term| match b.resolve(t, s) {
                Resolved::Object(o) => Some(o),
                Resolved::Class(_) => None,
            };
            for c in &schema.conditions {
                if self.vars[c.var as usize].is_none_or(|(cost, _)| cost == 0) {
                    continue;
                }
                let (Some(inst), Some(value)) =
                    (ground_inst(c, &term_of), ground_value(&c.value, &term_of))
                else {
                    continue;
                };
                readers.entry(inst).or_default().push((s, value));
            }
        }
        if readers.is_empty() {
            self.time.set(self.time.get() + started.elapsed());
            return 0.0;
        }
        let ground_only = |t: Term| match t {
            Term::Object(o) => Some(o),
            Term::Variable(_) => None,
        };
        for g in &ctx.task.goal {
            let (Some(inst), Some(value)) = (
                ground_inst(g, &ground_only),
                ground_value(&g.value, &ground_only),
            ) else {
                continue;
            };
            if let Some(list) = readers.get_mut(&inst) {
                list.push((GOAL_ID, value));
            }
        }
        // Necessarily before (the goal after every step).
        let before = |a: usize, c: usize| -> bool {
            if a == c || a == GOAL_ID {
                false
            } else if c == GOAL_ID {
                true
            } else {
                !plan
                    .orderings
                    .possibly_before(c, StepTime::AtEnd, a, StepTime::AtStart)
            }
        };
        // Per variable: summed remainder (once-assigned variables) or max.
        let mut per_var: FastMap<u32, u32> = Default::default();
        let mut best = 0u32;
        for (inst, list) in &readers {
            let (cost, once) = self.vars[inst.0 as usize].expect("assigned variable");
            let v0: GValue = match ctx.task.init.get(&(inst.0, inst.1.clone())) {
                None | Some(LValue::None) => None,
                Some(LValue::Part { part, args }) => {
                    Some((*part, args.iter().map(|t| t.as_object()).collect()))
                }
            };
            // Values, v0 first.
            let mut values: Vec<&GValue> = vec![&v0];
            let mut of: Vec<usize> = Vec::with_capacity(list.len());
            for (_, v) in list {
                let i = match values.iter().position(|x| *x == v) {
                    Some(i) => i,
                    None => {
                        values.push(v);
                        values.len() - 1
                    }
                };
                of.push(i);
            }
            let k = values.len();
            if k == 1 {
                continue;
            }
            let revisit_v0;
            let mut fvs = 0u32;
            if k <= MAX_VALUES {
                let mut adj = vec![0u64; k];
                for (x, &(sx, _)) in list.iter().enumerate() {
                    for (y, &(sy, _)) in list.iter().enumerate() {
                        let (u, v) = (of[x], of[y]);
                        if u != v && adj[u] >> v & 1 == 0 && before(sx, sy) {
                            adj[u] |= 1 << v;
                        }
                    }
                }
                // v0 read after another value.
                revisit_v0 = (1..k).any(|u| adj[u] & 1 != 0);
                // Feedback vertex set of G − v0.
                let mask = if k == 64 { u64::MAX } else { (1u64 << k) - 1 } & !1;
                fvs = fvs_lower_bound(&adj, mask);
            } else {
                // Start-value revisit only.
                revisit_v0 = list.iter().any(|&(s0, ref v)| {
                    *v == v0 && list.iter().any(|(s1, w)| *w != v0 && before(*s1, s0))
                });
            }
            let need = (k - 1) as u32 + revisit_v0 as u32 + fvs;
            // Committed steps that may assign the instance, with the read
            // values each may write (by index into `values`).
            let mut writers = 0u32;
            let mut targets: Vec<Vec<usize>> = Vec::new();
            for s in 1..=n {
                let schema = ctx.schema_of(plan, s);
                let compatible = |t: &Term, o: &Object| match b.resolve(*t, s) {
                    Resolved::Object(x) => x == *o,
                    Resolved::Class(c) => b.domain(c).contains(*o),
                };
                let mut may = false;
                let mut to: Vec<usize> = Vec::new();
                for a in &schema.assigns {
                    if a.fact.var != inst.0
                        || !a
                            .fact
                            .inv
                            .iter()
                            .zip(&inst.1)
                            .all(|(t, o)| compatible(t, o))
                    {
                        continue;
                    }
                    may = true;
                    for (i, v) in values.iter().enumerate() {
                        let ok = match (&a.fact.value, v) {
                            (LValue::None, None) => true,
                            (LValue::Part { part, args }, Some((q, objs))) => {
                                part == q
                                    && args.len() == objs.len()
                                    && args.iter().zip(objs).all(|(t, o)| compatible(t, o))
                            }
                            _ => false,
                        };
                        if ok && !to.contains(&i) {
                            to.push(i);
                        }
                    }
                }
                if may {
                    writers += 1;
                    targets.push(to);
                }
            }
            let rest = if self.matching && k <= MAX_VALUES {
                // Demands: one block per read value other than v0, a second
                // v0 block, and `fvs` blocks at any read value other than v0
                // (entered by writes of that value). A committed writer
                // enters at most one block, of a value it may write.
                let wild = k - 1 + revisit_v0 as usize;
                let mut demand: Vec<u32> = vec![1; k - 1];
                if revisit_v0 {
                    demand.push(1);
                }
                demand.push(fvs);
                let adj: Vec<Vec<usize>> = targets
                    .iter()
                    .map(|to| {
                        let mut e: Vec<usize> = Vec::new();
                        for &i in to {
                            if i == 0 {
                                if revisit_v0 {
                                    e.push(k - 1);
                                }
                            } else {
                                e.push(i - 1);
                            }
                        }
                        if fvs > 0 && to.iter().any(|&i| i != 0) {
                            e.push(wild);
                        }
                        e
                    })
                    .collect();
                let flow = super::proj::max_flow(&vec![1; adj.len()], &adj, &demand);
                need - flow
            } else {
                need.saturating_sub(writers)
            };
            let rest = rest * cost;
            if once {
                *per_var.entry(inst.0).or_default() += rest;
            } else {
                best = best.max(rest);
            }
        }
        best = per_var.values().fold(best, |a, &b| a.max(b));
        self.time.set(self.time.get() + started.elapsed());
        best as f32
    }
}

/// Whether the subgraph of `adj` induced by `mask` is acyclic.
fn acyclic(adj: &[u64], mask: u64) -> bool {
    // Kahn's algorithm over bitsets.
    let mut left = mask;
    loop {
        let mut removed = false;
        let mut m = left;
        while m != 0 {
            let u = m.trailing_zeros() as usize;
            m &= m - 1;
            // No in-edge from another remaining vertex.
            let has_in = {
                let mut p = left & !(1 << u);
                let mut found = false;
                while p != 0 {
                    let w = p.trailing_zeros() as usize;
                    p &= p - 1;
                    if adj[w] >> u & 1 != 0 {
                        found = true;
                        break;
                    }
                }
                found
            };
            if !has_in {
                left &= !(1 << u);
                removed = true;
            }
        }
        if left == 0 {
            return true;
        }
        if !removed {
            return false;
        }
    }
}

/// A shortest cycle within `mask` (as a vertex mask), by BFS from each
/// vertex: a BFS tree path s → … → v plus an edge v → s.
fn shortest_cycle(adj: &[u64], mask: u64) -> Option<u64> {
    let mut best: Option<(u32, u64)> = None;
    let mut parent = vec![usize::MAX; adj.len()];
    let mut m = mask;
    while m != 0 {
        let s = m.trailing_zeros() as usize;
        m &= m - 1;
        let mut queue = std::collections::VecDeque::new();
        let mut dist = vec![u32::MAX; adj.len()];
        dist[s] = 0;
        queue.push_back(s);
        while let Some(v) = queue.pop_front() {
            if best.is_some_and(|(d, _)| dist[v] + 1 >= d) {
                break;
            }
            if adj[v] >> s & 1 != 0 {
                let mut cyc = 0u64;
                let mut w = v;
                loop {
                    cyc |= 1 << w;
                    if w == s {
                        break;
                    }
                    w = parent[w];
                }
                best = Some((dist[v] + 1, cyc));
                break;
            }
            let mut out = adj[v] & mask;
            while out != 0 {
                let w = out.trailing_zeros() as usize;
                out &= out - 1;
                if dist[w] == u32::MAX {
                    dist[w] = dist[v] + 1;
                    parent[w] = v;
                    queue.push_back(w);
                }
            }
        }
    }
    best.map(|(_, c)| c)
}

/// A lower bound on the smallest feedback vertex set of the subgraph
/// induced by `mask`: a greedy packing of vertex-disjoint cycles, raised by
/// exhaustive search over small vertex subsets within [`FVS_BUDGET`].
fn fvs_lower_bound(adj: &[u64], mask: u64) -> u32 {
    if acyclic(adj, mask) {
        return 0;
    }
    let mut packing = 0u32;
    let mut left = mask;
    while let Some(c) = shortest_cycle(adj, left) {
        packing += 1;
        left &= !c;
    }
    let packing = packing.max(1);
    // Exact search: the least r for which some r-subset breaks every cycle;
    // when the budget runs out, every size below r has failed, so r is a
    // lower bound.
    let verts: Vec<usize> = (0..adj.len()).filter(|&v| mask >> v & 1 != 0).collect();
    let mut tried = 0usize;
    let mut r = packing as usize;
    loop {
        if r >= verts.len() {
            return r as u32;
        }
        // Enumerate r-subsets of verts (r >= 1).
        let mut idx: Vec<usize> = (0..r).collect();
        'subsets: loop {
            tried += 1;
            if tried > FVS_BUDGET {
                return r as u32;
            }
            let removed: u64 = idx.iter().fold(0, |a, &i| a | 1 << verts[i]);
            if acyclic(adj, mask & !removed) {
                return r as u32;
            }
            // Next combination in lexicographic order.
            let mut i = r;
            while i > 0 {
                i -= 1;
                if idx[i] < i + verts.len() - r {
                    idx[i] += 1;
                    for j in i + 1..r {
                        idx[j] = idx[j - 1] + 1;
                    }
                    continue 'subsets;
                }
            }
            break;
        }
        r += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(n: usize, edges: &[(usize, usize)]) -> Vec<u64> {
        let mut adj = vec![0u64; n];
        for &(u, v) in edges {
            adj[u] |= 1 << v;
        }
        adj
    }

    #[test]
    fn fvs_bounds() {
        let all = |n: usize| (1u64 << n) - 1;
        assert_eq!(fvs_lower_bound(&graph(3, &[(0, 1), (1, 2)]), all(3)), 0);
        assert_eq!(
            fvs_lower_bound(&graph(3, &[(0, 1), (1, 2), (2, 0)]), all(3)),
            1
        );
        // Two disjoint 2-cycles.
        assert_eq!(
            fvs_lower_bound(&graph(4, &[(0, 1), (1, 0), (2, 3), (3, 2)]), all(4)),
            2
        );
        // Two cycles sharing vertex 0: one vertex breaks both.
        assert_eq!(
            fvs_lower_bound(&graph(5, &[(0, 1), (1, 0), (0, 2), (2, 3), (3, 0)]), all(5)),
            1
        );
        // K4 (complete digraph): FVS 3.
        let mut e = Vec::new();
        for u in 0..4 {
            for v in 0..4 {
                if u != v {
                    e.push((u, v));
                }
            }
        }
        assert_eq!(fvs_lower_bound(&graph(4, &e), all(4)), 3);
        // Mask excludes vertex 0.
        assert_eq!(
            fvs_lower_bound(&graph(3, &[(0, 1), (1, 0), (1, 2)]), 0b110),
            0
        );
    }
}
