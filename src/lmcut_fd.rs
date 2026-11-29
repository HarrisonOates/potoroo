//! LM-cut with Fast Downward's tie-breaking (`POTOROO_LMCUT_FD=1` for the
//! ground planner, `POTOROO_LFDR_LMCUT_FD=1` for the lifted one).
//!
//! A line-by-line port of `heuristics/lm_cut_landmarks.cc` (FD 24.x with
//! goal-zone and border detection, both on by default), so that on the same
//! relaxed task it computes the same value as FD's `lmcut()`:
//!
//! * an artificial precondition (true initially) for operators without
//!   preconditions, and an artificial zero-cost goal operator whose
//!   preconditions are the goals in variable order;
//! * h_max by FD's adaptive queue: buckets popped last-in first-out, switched
//!   to a heap once a key is at least 100 and exceeds the number of pushes;
//!   an operator's supporter is the precondition popped last, and when its
//!   cost falls the supporter is re-chosen by FD's `update_h_max_supporter`
//!   (scan the preconditions in order, keep the first strictly dearer one);
//! * the goal plateau by FD's depth-first `mark_goal_plateau`, where each
//!   zero-cost achiever's supporter is first moved to an equally dear
//!   precondition that has no zero-cost achiever, or that is already in the
//!   goal zone (`break_supporter_ties`);
//! * the cut by FD's stack-based second exploration from the artificial
//!   precondition and the initial facts in variable order, and the cut's
//!   effects re-queued in cut order for the incremental h_max update.
//!
//! Any supporter choice gives an admissible LM-cut, so this is sound
//! whatever the order. Each evaluation starts from scratch, as FD does per
//! state. Disjunctive goals (lifted open conditions) become an artificial
//! fact with one zero-cost unit operator per member.
//!
//! Two routines compute it. `run_scratch` is the port, kept as the
//! reference (`POTOROO_LMCUT_FD_SCRATCH=1`). `run_fast` (the default) makes
//! the same queue operations in the same order, and so the same supporters,
//! cuts and value, but walks each fact's supported operators from a sorted
//! list instead of scanning every operator the fact is a precondition of
//! (`docs/lmcut-fd.md` §7). `POTOROO_LMCUT_FD_CHECK=1` runs both on every
//! evaluation and panics on a difference.
//!
//! What cannot be copied: once FD's queue becomes a heap it breaks key ties
//! by proposition address; here it breaks them by fact index.

use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::lmcut::{Cut, CutResult};

const INF: u32 = u32::MAX;

thread_local! {
    /// Evaluations compared in check mode.
    static CHECKED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Diagnostic ablations (`POTOROO_LMCUT_FD_ABLATE=heap,notie`), to
/// attribute differences to FD's ingredients.
fn ablate(name: &str) -> bool {
    static LIST: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    LIST.get_or_init(|| std::env::var("POTOROO_LMCUT_FD_ABLATE").unwrap_or_default())
        .split([',', '+'])
        .any(|item| item == name)
}
const NONE: u32 = u32::MAX;

/// FD's `AdaptiveQueue`: a bucket queue, popped last-in first-out within a
/// bucket, that turns into a heap for good once a pushed key is at least
/// 100 and larger than the pushes since the last clear.
struct FdQueue {
    buckets: Vec<Vec<u32>>,
    current: usize,
    entries: usize,
    pushes: i64,
    heap: Option<BinaryHeap<Reverse<(u32, u32)>>>,
    /// Keys are divided by this for the switch test (the lifted planner's
    /// costs are scaled).
    unit: u32,
}

impl FdQueue {
    fn new(unit: u32) -> Self {
        FdQueue {
            buckets: Vec::new(),
            current: 0,
            entries: 0,
            pushes: 0,
            // Ablation `heap`: a (cost, fact) heap from the start, the
            // order of the default routine's queue.
            heap: ablate("heap").then(BinaryHeap::new),
            unit: unit.max(1),
        }
    }

    #[inline(always)]
    fn push(&mut self, key: u32, value: u32) {
        // `key / unit >= 100` without a division on the common path.
        if self.heap.is_none() && u64::from(key) >= 100 * u64::from(self.unit) {
            self.maybe_switch(key);
        }
        if let Some(heap) = &mut self.heap {
            heap.push(Reverse((key, value)));
            return;
        }
        self.entries += 1;
        self.pushes += 1;
        let key = key as usize;
        if key >= self.buckets.len() {
            self.buckets.resize_with(key + 1, Vec::new);
        } else if key < self.current {
            self.current = key;
        }
        self.buckets[key].push(value);
    }

    #[cold]
    fn maybe_switch(&mut self, key: u32) {
        let k = i64::from(key / self.unit);
        if k > self.pushes {
            // Sorted extraction, as FD's `extract_sorted_entries`.
            let mut heap = BinaryHeap::with_capacity(self.entries);
            for (bucket_key, bucket) in self.buckets.iter_mut().enumerate().skip(self.current) {
                for &v in bucket.iter() {
                    heap.push(Reverse((bucket_key as u32, v)));
                }
                bucket.clear();
            }
            self.buckets = Vec::new();
            self.entries = 0;
            self.current = 0;
            self.heap = Some(heap);
        }
    }

    #[inline]
    fn pop(&mut self) -> Option<(u32, u32)> {
        if let Some(heap) = &mut self.heap {
            return heap.pop().map(|Reverse(entry)| entry);
        }
        if self.entries == 0 {
            return None;
        }
        self.entries -= 1;
        while self.buckets[self.current].is_empty() {
            self.current += 1;
        }
        let value = self.buckets[self.current].pop().expect("non-empty bucket");
        Some((self.current as u32, value))
    }

    fn clear(&mut self) {
        if let Some(heap) = &mut self.heap {
            heap.clear();
            return;
        }
        let from = self.current.min(self.buckets.len());
        for bucket in &mut self.buckets[from..] {
            if self.entries == 0 {
                break;
            }
            self.entries -= bucket.len();
            bucket.clear();
        }
        self.current = 0;
        self.entries = 0;
        self.pushes = 0;
    }

    fn add_virtual_pushes(&mut self, n: i64) {
        if self.heap.is_none() {
            self.pushes += n;
        }
    }
}

/// Compressed rows: row `i` is `items[start[i]..start[i + 1]]`.
#[derive(Debug, Clone, Default)]
struct Rows {
    start: Vec<u32>,
    items: Vec<u32>,
}

impl Rows {
    fn from<'a>(rows: impl Iterator<Item = &'a [u32]>) -> Self {
        let mut start = vec![0u32];
        let mut items = Vec::new();
        for row in rows {
            items.extend_from_slice(row);
            start.push(u32::try_from(items.len()).expect("graph fits u32 indices"));
        }
        Rows { start, items }
    }

    #[inline(always)]
    fn row(&self, i: usize) -> &[u32] {
        &self.items[self.start[i] as usize..self.start[i + 1] as usize]
    }
}

struct Scratch {
    queue: FdQueue,
    h: Vec<u32>,
    zone: Vec<u32>,
    before: Vec<u32>,
    round: u32,
    unsat: Vec<u32>,
    sup: Vec<u32>,
    sup_cost: Vec<u32>,
    cost: Vec<u32>,
    /// The goal operator's preconditions (facts or artificial `or` facts).
    goals: Vec<u32>,
    /// Per `or` fact: its members (`or_members[or_start[i]..or_start[i+1]]`).
    or_start: Vec<u32>,
    or_members: Vec<u32>,
    /// Per fact: the `or` operators it is the precondition of, as a linked
    /// list over `or_next`, valid when `ext_stamp[fact] == stamp`.
    ext_head: Vec<u32>,
    ext_stamp: Vec<u32>,
    goal_stamp: Vec<u32>,
    stamp: u32,
    or_next: Vec<u32>,
    or_fact_of: Vec<u32>,
    or_member_of: Vec<u32>,
    initial: Vec<u32>,
    stack: Vec<(u32, u32)>,
    cut: Vec<u32>,
    /// Evaluations whose queue was a heap (diagnostic).
    heap_evals: u64,
    singles: Vec<u32>,
    // The fast routine's own state (empty in the from-scratch one).
    /// Per reached fact: the task operators it is the h_max supporter of,
    /// in operator order (FD's `precondition_of` order, filtered).
    children: Children,
    /// Operators with an effect in this round's goal zone.
    touches: Vec<u32>,
    /// Per fact: its achievers of cost 0 now.
    zero: Vec<u32>,
    /// Operators that became free in this evaluation, to undo `zero`.
    zeroed: Vec<u32>,
    zmark: Vec<u32>,
    /// The second exploration's stack.
    dfs: Vec<u32>,
}

impl Scratch {
    fn new(num_facts: usize, unit: u32) -> Self {
        Scratch {
            queue: FdQueue::new(unit),
            h: Vec::new(),
            zone: Vec::new(),
            before: Vec::new(),
            round: 0,
            unsat: Vec::new(),
            sup: Vec::new(),
            sup_cost: Vec::new(),
            cost: Vec::new(),
            goals: Vec::new(),
            or_start: Vec::new(),
            or_members: Vec::new(),
            ext_head: vec![NONE; num_facts],
            ext_stamp: vec![0; num_facts],
            goal_stamp: vec![0; num_facts],
            stamp: 0,
            or_next: Vec::new(),
            or_fact_of: Vec::new(),
            or_member_of: Vec::new(),
            initial: Vec::new(),
            stack: Vec::new(),
            cut: Vec::new(),
            heap_evals: 0,
            singles: Vec::new(),
            children: Children::default(),
            touches: Vec::new(),
            zero: Vec::new(),
            zeroed: Vec::new(),
            zmark: Vec::new(),
            dfs: Vec::new(),
        }
    }
}

/// Which routine [`FdLmCut::evaluate`] runs: the fast one (default), the
/// from-scratch reference (`POTOROO_LMCUT_FD_SCRATCH=1`), or both with their
/// results compared (`POTOROO_LMCUT_FD_CHECK=1`, panics on a difference).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Fast,
    Scratch,
    Check,
}

/// The evaluation's numbering, from [`FdLmCut::setup`].
#[derive(Clone, Copy)]
struct Layout {
    num_nodes: usize,
    num_or_ops: usize,
    goal_op: u32,
    num_ops: usize,
}

/// LM-cut over a relaxed operator graph with FD's tie-breaking.
pub(crate) struct FdLmCut {
    num_facts: usize,
    num_actions: usize,
    pre: Rows,
    eff: Rows,
    pre_of: Rows,
    eff_of: Rows,
    no_pre: Vec<u32>,
    base_costs: Vec<u32>,
    initial: Vec<u32>,
    /// Per operator: its precondition count, at least 1 (the artificial
    /// precondition).
    base_unsat: Vec<u32>,
    no_tie: bool,
    mode: Mode,
    scratch: RefCell<Scratch>,
    fast: RefCell<Scratch>,
}

/// Node and operator numbering inside one evaluation: facts, then the
/// artificial precondition, the artificial goal, and the `or` facts;
/// operators, then the `or` operators and the goal operator.
impl FdLmCut {
    /// `actions[i]` = (preconditions, effects) in FD's order (prevail
    /// conditions then effect conditions; effects in file order), `costs[i]`
    /// its cost; `initial` the initial facts in variable order. `unit` is the
    /// cost of one plan step, for the queue's switch test.
    pub(crate) fn new(
        num_facts: usize,
        actions: &[(Vec<usize>, Vec<usize>)],
        costs: &[u32],
        initial: &[usize],
        unit: u32,
    ) -> Self {
        let num_actions = actions.len();
        let to32 = |v: &[usize]| v.iter().map(|&x| x as u32).collect::<Vec<u32>>();
        let pres: Vec<Vec<u32>> = actions.iter().map(|(p, _)| to32(p)).collect();
        let effs: Vec<Vec<u32>> = actions.iter().map(|(_, e)| to32(e)).collect();
        let mut pre_of = vec![Vec::new(); num_facts];
        let mut eff_of = vec![Vec::new(); num_facts];
        let mut no_pre = Vec::new();
        for (a, (p, e)) in pres.iter().zip(&effs).enumerate() {
            if p.is_empty() {
                no_pre.push(a as u32);
            }
            for &f in p {
                pre_of[f as usize].push(a as u32);
            }
            for &f in e {
                eff_of[f as usize].push(a as u32);
            }
        }
        let mut base_zero = vec![0u32; num_facts];
        for (e, &c) in effs.iter().zip(costs) {
            if c == 0 {
                for &f in e {
                    base_zero[f as usize] += 1;
                }
            }
        }
        // The fast routine's supporter lists hold each operator once, so it
        // needs operators without a repeated precondition.
        let fast_ok = pres.iter().all(|p| {
            let mut sorted = p.clone();
            sorted.sort_unstable();
            sorted.windows(2).all(|w| w[0] != w[1])
        });
        let flag = |name: &str| std::env::var(name).is_ok_and(|v| v == "1");
        let mode = if flag("POTOROO_LMCUT_FD_SCRATCH") || !fast_ok {
            Mode::Scratch
        } else if flag("POTOROO_LMCUT_FD_CHECK") {
            Mode::Check
        } else {
            Mode::Fast
        };
        let mut fast = Scratch::new(num_facts, unit);
        if mode != Mode::Scratch {
            fast.children = Children {
                base: pre_of
                    .iter()
                    .scan(0u32, |at, row| {
                        let base = *at;
                        *at += row.len() as u32;
                        Some(base)
                    })
                    .collect(),
                len: vec![0; num_facts],
                items: vec![0; pre_of.iter().map(Vec::len).sum()],
            };
            fast.zero = base_zero;
            fast.zmark = vec![0; num_actions];
        }
        FdLmCut {
            num_facts,
            num_actions,
            base_unsat: pres.iter().map(|p| (p.len() as u32).max(1)).collect(),
            no_tie: ablate("notie"),
            mode,
            pre: Rows::from(pres.iter().map(Vec::as_slice)),
            eff: Rows::from(effs.iter().map(Vec::as_slice)),
            pre_of: Rows::from(pre_of.iter().map(Vec::as_slice)),
            eff_of: Rows::from(eff_of.iter().map(Vec::as_slice)),
            no_pre,
            base_costs: costs.to_vec(),
            initial: to32(initial),
            scratch: RefCell::new(Scratch::new(num_facts, unit)),
            fast: RefCell::new(fast),
        }
    }

    /// Evaluations so far whose queue had become a heap.
    #[cfg(test)]
    pub(crate) fn heap_evaluations(&self) -> u64 {
        self.scratch.borrow().heap_evals + self.fast.borrow().heap_evals
    }

    /// LM-cut from the initial facts plus `extra_initial`, with the costs in
    /// `decreases` (action, cost) where lower than the base cost, to the
    /// goals: goal `i` is the disjunction `members[ends[i - 1]..ends[i]]`.
    /// `None`: a goal is relaxed-unreachable.
    pub(crate) fn evaluate(
        &self,
        extra_initial: &[usize],
        decreases: &[(usize, u32)],
        members: &[usize],
        ends: &[usize],
    ) -> Option<CutResult> {
        self.dispatch(extra_initial, decreases, members, ends, true)
    }

    /// [`Self::evaluate`]'s value only (no cut lists are built).
    pub(crate) fn evaluate_value(
        &self,
        extra_initial: &[usize],
        decreases: &[(usize, u32)],
        members: &[usize],
        ends: &[usize],
    ) -> Option<u64> {
        self.dispatch(extra_initial, decreases, members, ends, false)
            .map(|r| r.value)
    }

    fn dispatch(
        &self,
        extra_initial: &[usize],
        decreases: &[(usize, u32)],
        members: &[usize],
        ends: &[usize],
        want_cuts: bool,
    ) -> Option<CutResult> {
        if ends.is_empty() {
            return Some(CutResult {
                value: 0,
                cuts: Vec::new(),
            });
        }
        let scratch = |want_cuts: bool| {
            let mut guard = self.scratch.borrow_mut();
            let s = &mut *guard;
            let layout = self.setup(s, extra_initial, decreases, members, ends)?;
            let mut result = self.run_scratch(s, layout)?;
            if !want_cuts {
                result.cuts.clear();
            }
            Some(result)
        };
        let fast = |want_cuts: bool| {
            let mut guard = self.fast.borrow_mut();
            let s = &mut *guard;
            let layout = self.setup(s, extra_initial, decreases, members, ends)?;
            self.run_fast(s, layout, decreases, want_cuts)
        };
        match self.mode {
            Mode::Fast => fast(want_cuts),
            Mode::Scratch => scratch(want_cuts),
            Mode::Check => {
                let reference = scratch(true);
                let got = fast(true);
                assert_eq!(
                    got, reference,
                    "fast LM-cut differs from the from-scratch port: extra {extra_initial:?} decreases {decreases:?} \
                     members {members:?} ends {ends:?}"
                );
                CHECKED.with(|c| {
                    let n = c.get() + 1;
                    c.set(n);
                    if n.is_power_of_two() || n % 1000 == 0 {
                        eprintln!("lmcut-fd check: {n} evaluations equal");
                    }
                });
                if want_cuts {
                    reference
                } else {
                    reference.map(|r| CutResult {
                        value: r.value,
                        cuts: Vec::new(),
                    })
                }
            }
        }
    }

    /// The evaluation's goals, `or` operators, costs and initial facts in
    /// `s`. `None`: a goal has no member.
    fn setup(
        &self,
        s: &mut Scratch,
        extra_initial: &[usize],
        decreases: &[(usize, u32)],
        members: &[usize],
        ends: &[usize],
    ) -> Option<Layout> {
        let nf = self.num_facts;
        let na = self.num_actions;
        s.stamp = s.stamp.wrapping_add(1);
        if s.stamp == 0 {
            s.ext_stamp.fill(0);
            s.goal_stamp.fill(0);
            s.zmark.fill(0);
            s.stamp = 1;
        }
        let stamp = s.stamp;

        // Goals: singletons in fact order (FD's goal order is variable
        // order), then one `or` fact per real disjunction.
        s.goals.clear();
        s.or_start.clear();
        s.or_members.clear();
        s.or_start.push(0);
        let mut begin = 0;
        let mut singles = std::mem::take(&mut s.singles);
        singles.clear();
        for &end in ends {
            let goal = &members[begin..end];
            begin = end;
            match goal.len() {
                0 => {
                    s.singles = singles;
                    return None;
                }
                1 => singles.push(goal[0] as u32),
                _ => {
                    let first = s.or_members.len();
                    s.or_members.extend(goal.iter().map(|&f| f as u32));
                    s.or_members[first..].sort_unstable();
                    let mut w = first;
                    for r in first..s.or_members.len() {
                        if r == first || s.or_members[r] != s.or_members[w - 1] {
                            s.or_members[w] = s.or_members[r];
                            w += 1;
                        }
                    }
                    s.or_members.truncate(w);
                    if w - first == 1 {
                        singles.push(s.or_members[first]);
                        s.or_members.truncate(first);
                    } else {
                        s.or_start.push(s.or_members.len() as u32);
                    }
                }
            }
        }
        singles.sort_unstable();
        singles.dedup();
        let num_or = s.or_start.len() - 1;
        let num_nodes = nf + 2 + num_or;
        // `or` operators: one per (member, or fact).
        s.or_next.clear();
        s.or_fact_of.clear();
        s.or_member_of.clear();
        for i in 0..num_or {
            for k in s.or_start[i]..s.or_start[i + 1] {
                let member = s.or_members[k as usize];
                s.or_fact_of.push((nf + 2 + i) as u32);
                s.or_member_of.push(member);
                s.or_next.push(NONE);
            }
        }
        // Per fact, its `or` operators in order (linked list, built in
        // reverse so that it reads forwards).
        for op in (0..s.or_fact_of.len()).rev() {
            let member = s.or_member_of[op] as usize;
            if s.ext_stamp[member] != stamp {
                s.ext_stamp[member] = stamp;
                s.ext_head[member] = NONE;
            }
            s.or_next[op] = s.ext_head[member];
            s.ext_head[member] = op as u32;
        }
        for &g in &singles {
            s.goal_stamp[g as usize] = stamp;
        }
        s.goals.extend_from_slice(&singles);
        s.singles = singles;
        s.goals.extend((0..num_or).map(|i| (nf + 2 + i) as u32));
        let num_or_ops = s.or_fact_of.len();
        let goal_op = (na + num_or_ops) as u32;
        let num_ops = na + num_or_ops + 1;

        // Costs.
        s.cost.clear();
        s.cost.extend_from_slice(&self.base_costs);
        for &(a, c) in decreases {
            if c < s.cost[a] {
                s.cost[a] = c;
            }
        }
        s.cost.resize(num_ops, 0);

        // Initial facts: the base ones in variable order, then the extra
        // ones, each once.
        s.initial.clear();
        s.initial.extend_from_slice(&self.initial);
        s.initial.extend(extra_initial.iter().map(|&f| f as u32));
        Some(Layout {
            num_nodes,
            num_or_ops,
            goal_op,
            num_ops,
        })
    }

    /// The from-scratch port, FD's code line by line: the reference.
    fn run_scratch(&self, s: &mut Scratch, layout: Layout) -> Option<CutResult> {
        let nf = self.num_facts;
        let na = self.num_actions;
        let start = nf as u32;
        let art_goal = nf as u32 + 1;
        let stamp = s.stamp;
        let Layout {
            num_nodes,
            num_or_ops,
            goal_op,
            num_ops,
        } = layout;

        // first_exploration
        s.h.clear();
        s.h.resize(num_nodes, INF);
        if s.zone.len() < num_nodes {
            s.zone.resize(num_nodes, 0);
            s.before.resize(num_nodes, 0);
        }
        s.unsat.clear();
        s.unsat
            .extend((0..na).map(|a| (self.pre.row(a).len() as u32).max(1)));
        s.unsat.extend(std::iter::repeat_n(1, num_or_ops));
        s.unsat.push(s.goals.len() as u32);
        s.sup.clear();
        s.sup.resize(num_ops, NONE);
        s.sup_cost.clear();
        s.sup_cost.resize(num_ops, INF);
        s.queue.clear();
        if s.queue.heap.is_some() {
            s.heap_evals += 1;
        }

        let ctx = Ctx {
            t: self,
            nf,
            na,
            goal_op,
            art_goal,
            start,
            stamp,
        };
        for i in 0..s.initial.len() {
            let f = s.initial[i];
            ctx.enqueue(s, f, 0);
        }
        ctx.enqueue(s, start, 0);
        while let Some((popped, p)) = s.queue.pop() {
            if s.h[p as usize] < popped {
                continue;
            }
            ctx.for_each_pre_of(s, p, |s, op| {
                s.unsat[op as usize] -= 1;
                if s.unsat[op as usize] == 0 {
                    s.sup[op as usize] = p;
                    s.sup_cost[op as usize] = popped;
                    let target = popped.saturating_add(s.cost[op as usize]);
                    ctx.for_each_eff(s, op, |s, e| ctx.enqueue(s, e, target));
                }
            });
        }
        if s.h[art_goal as usize] == INF {
            return None;
        }

        let mut total = 0u64;
        let mut cuts = Vec::new();
        while s.h[art_goal as usize] != 0 {
            s.round = s.round.wrapping_add(1);
            if s.round == 0 {
                s.zone.fill(0);
                s.before.fill(0);
                s.round = 1;
            }
            let round = s.round;
            // mark_goal_plateau(artificial goal), depth first.
            s.stack.clear();
            s.zone[art_goal as usize] = round;
            s.stack.push((art_goal, 0));
            while let Some(&(node, index)) = s.stack.last() {
                let Some(achiever) = ctx.achiever(s, node, index) else {
                    s.stack.pop();
                    continue;
                };
                s.stack.last_mut().expect("frame").1 += 1;
                if s.cost[achiever as usize] != 0 {
                    continue;
                }
                ctx.break_supporter_ties(s, achiever);
                let sub = s.sup[achiever as usize];
                if sub != NONE && s.zone[sub as usize] != round {
                    s.zone[sub as usize] = round;
                    s.stack.push((sub, 0));
                }
            }

            // second_exploration
            s.cut.clear();
            s.stack.clear();
            s.before[start as usize] = round;
            s.stack.push((start, 0));
            for i in 0..s.initial.len() {
                let f = s.initial[i];
                if s.before[f as usize] != round {
                    s.before[f as usize] = round;
                    s.stack.push((f, 0));
                }
            }
            while let Some((p, _)) = s.stack.pop() {
                ctx.for_each_pre_of(s, p, |s, op| {
                    if s.sup[op as usize] != p {
                        return;
                    }
                    let mut reached_goal_zone = false;
                    ctx.for_each_eff(s, op, |s, e| {
                        if !reached_goal_zone && s.zone[e as usize] == round {
                            reached_goal_zone = true;
                        }
                    });
                    if reached_goal_zone {
                        s.cut.push(op);
                    } else {
                        ctx.for_each_eff(s, op, |s, e| {
                            if s.before[e as usize] != round {
                                s.before[e as usize] = round;
                                s.stack.push((e, 0));
                            }
                        });
                    }
                });
            }

            let Some(cut_cost) = s.cut.iter().map(|&op| s.cost[op as usize]).min() else {
                // FD asserts a non-empty cut. Stopping here keeps the sum of
                // the cuts found, still a lower bound.
                debug_assert!(false, "empty cut");
                break;
            };
            if cut_cost == 0 {
                debug_assert!(false, "zero-cost cut");
                break;
            }
            total += u64::from(cut_cost);
            for i in 0..s.cut.len() {
                let op = s.cut[i] as usize;
                s.cost[op] -= cut_cost;
            }
            cuts.push(Cut {
                operators: s.cut.iter().map(|&op| op as usize).collect(),
                weight: cut_cost,
            });

            // first_exploration_incremental
            s.queue.add_virtual_pushes((nf + 2) as i64);
            for i in 0..s.cut.len() {
                let op = s.cut[i];
                let target = s.sup_cost[op as usize].saturating_add(s.cost[op as usize]);
                ctx.for_each_eff(s, op, |s, e| ctx.enqueue(s, e, target));
            }
            while let Some((popped, p)) = s.queue.pop() {
                let prop_cost = s.h[p as usize];
                if prop_cost < popped {
                    continue;
                }
                ctx.for_each_pre_of(s, p, |s, op| {
                    let o = op as usize;
                    if s.sup[o] != p {
                        return;
                    }
                    let old = s.sup_cost[o];
                    if old <= prop_cost {
                        return;
                    }
                    // update_h_max_supporter
                    let mut best = s.sup[o];
                    ctx.for_each_pre(s, op, |s, pre| {
                        if s.h[pre as usize] > s.h[best as usize] {
                            best = pre;
                        }
                    });
                    s.sup[o] = best;
                    let new = s.h[best as usize];
                    s.sup_cost[o] = new;
                    if new != old {
                        let target = new.saturating_add(s.cost[o]);
                        ctx.for_each_eff(s, op, |s, e| ctx.enqueue(s, e, target));
                    }
                });
            }
        }
        Some(CutResult { value: total, cuts })
    }

    /// The fast routine. It makes the reference's queue operations in the
    /// same order, so it finds the same h_max values, supporters, cuts and
    /// value (the queue's LIFO order and its switch to a heap included).
    /// What changes is how the graph is walked:
    ///
    /// * per fact, the task operators it is the h_max supporter of, in
    ///   operator order (recorded as the first exploration completes them,
    ///   moved when a supporter changes): the second exploration and the
    ///   incremental h_max update visit exactly the operators that FD's
    ///   scan of `precondition_of` accepts (`supporter == fact`), in its
    ///   order, without scanning the rest;
    /// * the plateau walk lists every zone node's achievers, so it marks
    ///   the operators with an effect in the zone, and the second
    ///   exploration's cut test is one look-up;
    /// * the second exploration does not stack facts that support nothing
    ///   (popping them would do nothing);
    /// * per fact, a count of its zero-cost achievers, for FD's border test;
    /// * no allocation per call, and no cut lists when only the value is
    ///   wanted.
    fn run_fast(
        &self,
        s: &mut Scratch,
        layout: Layout,
        decreases: &[(usize, u32)],
        want_cuts: bool,
    ) -> Option<CutResult> {
        let nf = self.num_facts;
        let na = self.num_actions;
        let start = nf as u32;
        let art_goal = nf as u32 + 1;
        let stamp = s.stamp;
        let Layout {
            num_nodes,
            num_or_ops,
            goal_op,
            num_ops,
        } = layout;

        // first_exploration, as the reference.
        s.h.clear();
        s.h.resize(num_nodes, INF);
        if s.zone.len() < num_nodes {
            s.zone.resize(num_nodes, 0);
            s.before.resize(num_nodes, 0);
        }
        s.unsat.clear();
        s.unsat.extend_from_slice(&self.base_unsat);
        s.unsat.extend(std::iter::repeat_n(1, num_or_ops));
        s.unsat.push(s.goals.len() as u32);
        s.sup.clear();
        s.sup.resize(num_ops, NONE);
        s.sup_cost.clear();
        s.sup_cost.resize(num_ops, INF);
        s.queue.clear();
        if s.queue.heap.is_some() {
            s.heap_evals += 1;
        }

        let ctx = Ctx {
            t: self,
            nf,
            na,
            goal_op,
            art_goal,
            start,
            stamp,
        };
        for i in 0..s.initial.len() {
            let f = s.initial[i];
            ctx.enqueue(s, f, 0);
        }
        ctx.enqueue(s, start, 0);
        while let Some((popped, p)) = s.queue.pop() {
            if s.h[p as usize] < popped {
                continue;
            }
            let n = p as usize;
            if n < nf {
                // The task operators inline; the `or` and goal operators as
                // the reference. The operators `p` completes get `p` as
                // their supporter, in operator order: its supporter list
                // (each reached fact is popped once at its cost).
                s.children.len[n] = 0;
                for &op in self.pre_of.row(n) {
                    let o = op as usize;
                    s.unsat[o] -= 1;
                    if s.unsat[o] == 0 {
                        s.children.push(p, op);
                        s.sup[o] = p;
                        s.sup_cost[o] = popped;
                        let target = popped.saturating_add(s.cost[o]);
                        for &e in self.eff.row(o) {
                            ctx.enqueue(s, e, target);
                        }
                    }
                }
                if s.ext_stamp[n] == stamp {
                    let mut op = s.ext_head[n];
                    while op != NONE {
                        let next = s.or_next[op as usize];
                        ctx.fire_first(s, na as u32 + op, p, popped);
                        op = next;
                    }
                }
                if s.goal_stamp[n] == stamp {
                    ctx.fire_first(s, goal_op, p, popped);
                }
            } else {
                ctx.for_each_pre_of(s, p, |s, op| ctx.fire_first(s, op, p, popped));
            }
        }
        if s.h[art_goal as usize] == INF {
            return None;
        }

        // The supporter lists of unreached facts are stale, and never read:
        // supporters are reached.
        if s.touches.len() < num_ops {
            s.touches.resize(num_ops, 0);
        }
        // Zero-cost achiever counts: the base's plus the operators this
        // evaluation makes free.
        s.zeroed.clear();
        for &(a, _) in decreases {
            if s.cost[a] == 0 && self.base_costs[a] != 0 && s.zmark[a] != stamp {
                s.zmark[a] = stamp;
                s.zeroed.push(a as u32);
                for &e in self.eff.row(a) {
                    s.zero[e as usize] += 1;
                }
            }
        }
        let result = self.fast_rounds(s, &ctx, want_cuts);
        for i in 0..s.zeroed.len() {
            let a = s.zeroed[i] as usize;
            for &e in self.eff.row(a) {
                s.zero[e as usize] -= 1;
            }
        }
        Some(result)
    }

    fn fast_rounds(&self, s: &mut Scratch, ctx: &Ctx, want_cuts: bool) -> CutResult {
        let nf = self.num_facts;
        let na = self.num_actions;
        let Ctx {
            start,
            art_goal,
            goal_op,
            stamp,
            ..
        } = *ctx;
        let mut total = 0u64;
        let mut cuts = Vec::new();
        while s.h[art_goal as usize] != 0 {
            s.round = s.round.wrapping_add(1);
            if s.round == 0 {
                s.zone.fill(0);
                s.before.fill(0);
                s.touches.fill(0);
                s.round = 1;
            }
            let round = s.round;
            // mark_goal_plateau(artificial goal), depth first.
            s.stack.clear();
            s.zone[art_goal as usize] = round;
            s.stack.push((art_goal, 0));
            while let Some(&(node, index)) = s.stack.last() {
                let n = node as usize;
                let achiever = if n < nf {
                    // Mark the costly achievers in one sweep, up to the
                    // next zero-cost one (FD recurses there).
                    let row = self.eff_of.row(n);
                    let mut i = index as usize;
                    while i < row.len() && s.cost[row[i] as usize] != 0 {
                        s.touches[row[i] as usize] = round;
                        i += 1;
                    }
                    s.stack.last_mut().expect("frame").1 = i as u32;
                    row.get(i).copied()
                } else {
                    ctx.achiever(s, node, index)
                };
                let Some(achiever) = achiever else {
                    s.stack.pop();
                    continue;
                };
                s.stack.last_mut().expect("frame").1 += 1;
                s.touches[achiever as usize] = round;
                if s.cost[achiever as usize] != 0 {
                    continue;
                }
                self.fast_break_ties(s, ctx, achiever);
                let sub = s.sup[achiever as usize];
                if sub != NONE && s.zone[sub as usize] != round {
                    s.zone[sub as usize] = round;
                    s.stack.push((sub, 0));
                }
            }

            // second_exploration, over the supporter lists.
            {
                let Scratch {
                    children,
                    sup,
                    touches,
                    before,
                    dfs,
                    cut,
                    or_fact_of,
                    ext_head,
                    ext_stamp,
                    goal_stamp,
                    or_next,
                    initial,
                    ..
                } = &mut *s;
                let touches = &touches[..];
                let sup = &sup[..];
                let before = &mut before[..];
                let (eff_start, eff_items) = (&self.eff.start[..], &self.eff.items[..]);
                // An operator has an effect in the zone exactly when the
                // plateau walk, which lists every zone node's achievers,
                // marked it. The `or` and goal operators:
                let other =
                    |op: u32, before: &mut [u32], dfs: &mut Vec<u32>, cut: &mut Vec<u32>| {
                        if touches[op as usize] == round {
                            cut.push(op);
                        } else {
                            let e = if op == goal_op {
                                art_goal
                            } else {
                                or_fact_of[op as usize - na]
                            };
                            if before[e as usize] != round {
                                before[e as usize] = round;
                                dfs.push(e);
                            }
                        }
                    };
                cut.clear();
                dfs.clear();
                before[start as usize] = round;
                dfs.push(start);
                for &f in initial.iter() {
                    if before[f as usize] != round {
                        before[f as usize] = round;
                        dfs.push(f);
                    }
                }
                while let Some(p) = dfs.pop() {
                    let n = p as usize;
                    let ops = if p == start {
                        &self.no_pre[..]
                    } else if n < nf {
                        children.row(n)
                    } else {
                        &[]
                    };
                    // The task's operators: `p` supports each (for the
                    // artificial precondition, every reached one).
                    for &op in ops {
                        let o = op as usize;
                        if touches[o] == round {
                            cut.push(op);
                            continue;
                        }
                        for &e in &eff_items[eff_start[o] as usize..eff_start[o + 1] as usize] {
                            let e = e as usize;
                            if before[e] != round {
                                before[e] = round;
                                // A fact that supports nothing would be
                                // popped to no effect: marked only.
                                if children.len[e] != 0
                                    || ext_stamp[e] == stamp
                                    || goal_stamp[e] == stamp
                                {
                                    dfs.push(e as u32);
                                }
                            }
                        }
                    }
                    if n < nf && p != start {
                        if ext_stamp[n] == stamp {
                            let mut op = ext_head[n];
                            while op != NONE {
                                let next = or_next[op as usize];
                                let o = na as u32 + op;
                                if sup[o as usize] == p {
                                    other(o, before, dfs, cut);
                                }
                                op = next;
                            }
                        }
                        if goal_stamp[n] == stamp && sup[goal_op as usize] == p {
                            other(goal_op, before, dfs, cut);
                        }
                    } else if p > art_goal && sup[goal_op as usize] == p {
                        other(goal_op, before, dfs, cut);
                    }
                }
            }

            let Some(cut_cost) = s.cut.iter().map(|&op| s.cost[op as usize]).min() else {
                debug_assert!(false, "empty cut");
                break;
            };
            if cut_cost == 0 {
                debug_assert!(false, "zero-cost cut");
                break;
            }
            total += u64::from(cut_cost);
            for i in 0..s.cut.len() {
                let op = s.cut[i] as usize;
                s.cost[op] -= cut_cost;
                if s.cost[op] == 0 && op < na {
                    s.zeroed.push(op as u32);
                    for &e in self.eff.row(op) {
                        s.zero[e as usize] += 1;
                    }
                }
            }
            if want_cuts {
                cuts.push(Cut {
                    operators: s.cut.iter().map(|&op| op as usize).collect(),
                    weight: cut_cost,
                });
            }

            // first_exploration_incremental, over the supporter lists.
            s.queue.add_virtual_pushes((nf + 2) as i64);
            for i in 0..s.cut.len() {
                let op = s.cut[i];
                let target = s.sup_cost[op as usize].saturating_add(s.cost[op as usize]);
                ctx.for_each_eff(s, op, |s, e| ctx.enqueue(s, e, target));
            }
            while let Some((popped, p)) = s.queue.pop() {
                let prop_cost = s.h[p as usize];
                if prop_cost < popped {
                    continue;
                }
                let n = p as usize;
                if n < nf {
                    // An operator that leaves `p` is removed from its list
                    // in place; none joins it meanwhile.
                    // FD's step per operator, inline for the task's
                    // operators (each is in `p`'s list, so `p` supports it).
                    // The operators that stay are compacted in place; none
                    // joins `p`'s list meanwhile.
                    let base = s.children.base[n] as usize;
                    let len = s.children.len[n] as usize;
                    let mut kept = base;
                    for k in base..base + len {
                        let op = s.children.items[k];
                        let o = op as usize;
                        let old = s.sup_cost[o];
                        if old <= prop_cost {
                            s.children.items[kept] = op;
                            kept += 1;
                            continue;
                        }
                        // update_h_max_supporter
                        let mut best = p;
                        let mut best_h = s.h[n];
                        for &pre in self.pre.row(o) {
                            let h = s.h[pre as usize];
                            if h > best_h {
                                best = pre;
                                best_h = h;
                            }
                        }
                        if best == p {
                            s.children.items[kept] = op;
                            kept += 1;
                        } else {
                            s.children.insert(best, op);
                        }
                        s.sup[o] = best;
                        s.sup_cost[o] = best_h;
                        if best_h != old {
                            let target = best_h.saturating_add(s.cost[o]);
                            for &e in self.eff.row(o) {
                                ctx.enqueue(s, e, target);
                            }
                        }
                    }
                    s.children.len[n] = (kept - base) as u32;
                    if s.ext_stamp[n] == stamp {
                        let mut op = s.ext_head[n];
                        while op != NONE {
                            let next = s.or_next[op as usize];
                            self.fast_update(s, ctx, na as u32 + op, p, prop_cost);
                            op = next;
                        }
                    }
                    if s.goal_stamp[n] == stamp {
                        self.fast_update(s, ctx, goal_op, p, prop_cost);
                    }
                } else {
                    ctx.for_each_pre_of(s, p, |s, op| {
                        self.fast_update(s, ctx, op, p, prop_cost);
                    });
                }
            }
        }
        CutResult { value: total, cuts }
    }

    /// FD's per-operator step of `first_exploration_incremental`. `true`:
    /// the task operator `op` left `p`'s supporter list.
    #[inline]
    fn fast_update(&self, s: &mut Scratch, ctx: &Ctx, op: u32, p: u32, prop_cost: u32) -> bool {
        let o = op as usize;
        if s.sup[o] != p {
            return false;
        }
        let old = s.sup_cost[o];
        if old <= prop_cost {
            return false;
        }
        // update_h_max_supporter
        let mut best = p;
        ctx.for_each_pre(s, op, |s, pre| {
            if s.h[pre as usize] > s.h[best as usize] {
                best = pre;
            }
        });
        let moved = best != p && o < self.num_actions;
        if moved {
            s.children.relink(op, p, best);
        }
        s.sup[o] = best;
        let new = s.h[best as usize];
        s.sup_cost[o] = new;
        if new != old {
            let target = new.saturating_add(s.cost[o]);
            ctx.for_each_eff(s, op, |s, e| ctx.enqueue(s, e, target));
        }
        moved
    }

    /// FD's `break_supporter_ties`, with the border test by count.
    fn fast_break_ties(&self, s: &mut Scratch, ctx: &Ctx, op: u32) {
        let o = op as usize;
        if s.sup[o] == NONE || self.no_tie {
            return;
        }
        let target = s.sup_cost[o];
        let round = s.round;
        let nf = self.num_facts;
        let start = ctx.start;
        let mut chosen = NONE;
        ctx.for_each_pre(s, op, |s, pre| {
            if chosen != NONE || s.h[pre as usize] != target {
                return;
            }
            let no_zero_cost_achiever = if (pre as usize) < nf {
                s.zero[pre as usize] == 0
            } else {
                pre == start
            };
            if no_zero_cost_achiever || s.zone[pre as usize] == round {
                chosen = pre;
            }
        });
        if chosen != NONE {
            let current = s.sup[o];
            if chosen != current && o < self.num_actions {
                s.children.relink(op, current, chosen);
            }
            s.sup[o] = chosen;
        }
    }
}

/// Per fact, a sorted list of operators in a fixed slot of the fact's
/// `precondition_of` size (an operator's supporter is one of its
/// preconditions, so the slot is large enough): row `f` is
/// `items[base[f]..base[f] + len[f]]`.
#[derive(Default)]
struct Children {
    base: Vec<u32>,
    len: Vec<u32>,
    items: Vec<u32>,
}

impl Children {
    #[inline(always)]
    fn row(&self, f: usize) -> &[u32] {
        let b = self.base[f] as usize;
        &self.items[b..b + self.len[f] as usize]
    }

    /// Appends `op`, larger than every operator in the row.
    #[inline(always)]
    fn push(&mut self, f: u32, op: u32) {
        let f = f as usize;
        self.items[(self.base[f] + self.len[f]) as usize] = op;
        self.len[f] += 1;
    }

    /// Inserts `op`, not in the row, in order.
    fn insert(&mut self, f: u32, op: u32) {
        let f = f as usize;
        let b = self.base[f] as usize;
        let n = self.len[f] as usize;
        let j = self.items[b..b + n]
            .binary_search(&op)
            .expect_err("operator not yet in the list");
        self.items.copy_within(b + j..b + n, b + j + 1);
        self.items[b + j] = op;
        self.len[f] += 1;
    }

    /// Moves `op` from `from`'s row to `to`'s, keeping both sorted.
    fn relink(&mut self, op: u32, from: u32, to: u32) {
        let (from_f, b) = (from as usize, self.base[from as usize] as usize);
        let n = self.len[from_f] as usize;
        let i = self.items[b..b + n]
            .binary_search(&op)
            .expect("operator in its supporter's list");
        self.items.copy_within(b + i + 1..b + n, b + i);
        self.len[from_f] -= 1;
        self.insert(to, op);
    }
}

/// The evaluation's numbering, for the graph accessors.
struct Ctx<'a> {
    t: &'a FdLmCut,
    nf: usize,
    na: usize,
    goal_op: u32,
    art_goal: u32,
    start: u32,
    stamp: u32,
}

impl Ctx<'_> {
    #[inline(always)]
    fn enqueue(&self, s: &mut Scratch, node: u32, cost: u32) {
        let h = &mut s.h[node as usize];
        if *h == INF || *h > cost {
            *h = cost;
            s.queue.push(cost, node);
        }
    }

    /// First exploration: `op` has one precondition fewer to reach, `p`
    /// at `popped`.
    #[inline]
    fn fire_first(&self, s: &mut Scratch, op: u32, p: u32, popped: u32) {
        let o = op as usize;
        s.unsat[o] -= 1;
        if s.unsat[o] == 0 {
            s.sup[o] = p;
            s.sup_cost[o] = popped;
            let target = popped.saturating_add(s.cost[o]);
            self.for_each_eff(s, op, |s, e| self.enqueue(s, e, target));
        }
    }

    /// The operators `node` is a precondition of, in FD's order: the
    /// task's operators, the `or` operators, the goal operator.
    #[inline]
    fn for_each_pre_of(&self, s: &mut Scratch, node: u32, mut f: impl FnMut(&mut Scratch, u32)) {
        let n = node as usize;
        if node == self.start {
            for &op in &self.t.no_pre {
                f(s, op);
            }
            return;
        }
        if n < self.nf {
            for &op in self.t.pre_of.row(n) {
                f(s, op);
            }
            if s.ext_stamp[n] == self.stamp {
                let mut op = s.ext_head[n];
                while op != NONE {
                    let next = s.or_next[op as usize];
                    f(s, self.na as u32 + op);
                    op = next;
                }
            }
            if s.goal_stamp[n] == self.stamp {
                f(s, self.goal_op);
            }
            return;
        }
        if node > self.art_goal {
            // An `or` fact: a precondition of the goal operator only.
            f(s, self.goal_op);
        }
    }

    #[inline]
    fn for_each_eff(&self, s: &mut Scratch, op: u32, mut f: impl FnMut(&mut Scratch, u32)) {
        let o = op as usize;
        if o < self.na {
            for &e in self.t.eff.row(o) {
                f(s, e);
            }
        } else if op == self.goal_op {
            f(s, self.art_goal);
        } else {
            let fact = s.or_fact_of[o - self.na];
            f(s, fact);
        }
    }

    #[inline]
    fn for_each_pre(&self, s: &mut Scratch, op: u32, mut f: impl FnMut(&mut Scratch, u32)) {
        let o = op as usize;
        if o < self.na {
            let row = self.t.pre.row(o);
            if row.is_empty() {
                f(s, self.start);
            }
            for &p in row {
                f(s, p);
            }
        } else if op == self.goal_op {
            for i in 0..s.goals.len() {
                let g = s.goals[i];
                f(s, g);
            }
        } else {
            let member = s.or_member_of[o - self.na];
            f(s, member);
        }
    }

    /// The `index`-th achiever of `node`, in FD's order.
    #[inline]
    fn achiever(&self, s: &Scratch, node: u32, index: u32) -> Option<u32> {
        let n = node as usize;
        if n < self.nf {
            return self.t.eff_of.row(n).get(index as usize).copied();
        }
        if node == self.art_goal {
            return (index == 0).then_some(self.goal_op);
        }
        if node == self.start {
            return None;
        }
        // An `or` fact: its `or` operators, which are numbered in order.
        let i = n - self.nf - 2;
        let first = s.or_start[i] as usize;
        let count = s.or_start[i + 1] as usize - first;
        ((index as usize) < count).then(|| (self.na + first + index as usize) as u32)
    }

    fn has_no_zero_cost_achiever(&self, s: &Scratch, node: u32) -> bool {
        let mut index = 0;
        while let Some(a) = self.achiever(s, node, index) {
            if s.cost[a as usize] == 0 {
                return false;
            }
            index += 1;
        }
        true
    }

    fn break_supporter_ties(&self, s: &mut Scratch, op: u32) {
        let o = op as usize;
        // Ablation `notie`: FD with goal_zone_detection=false and
        // border_detection=false.
        if s.sup[o] == NONE || ablate("notie") {
            return;
        }
        let target = s.sup_cost[o];
        let round = s.round;
        let mut chosen = NONE;
        self.for_each_pre(s, op, |s, pre| {
            if chosen != NONE || s.h[pre as usize] != target {
                return;
            }
            if self.has_no_zero_cost_achiever(s, pre) || s.zone[pre as usize] == round {
                chosen = pre;
            }
        });
        if chosen != NONE {
            s.sup[o] = chosen;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Exact delete-relaxed cost by Dijkstra over fact sets (few facts only).
    fn h_plus(
        num_facts: usize,
        actions: &[(Vec<usize>, Vec<usize>)],
        costs: &[u32],
        initial: &[usize],
        goals: &[Vec<usize>],
    ) -> Option<u64> {
        let bit = |facts: &[usize]| facts.iter().fold(0u32, |m, &f| m | 1 << f);
        let start = bit(initial);
        let done = |state: u32| {
            goals
                .iter()
                .all(|g| g.iter().any(|&f| state & (1 << f) != 0))
        };
        let mut best = vec![u64::MAX; 1 << num_facts];
        let mut queue = BinaryHeap::new();
        best[start as usize] = 0;
        queue.push((Reverse(0u64), start));
        while let Some((Reverse(cost), state)) = queue.pop() {
            if cost != best[state as usize] {
                continue;
            }
            if done(state) {
                return Some(cost);
            }
            for (a, (pre, eff)) in actions.iter().enumerate() {
                let need = bit(pre);
                if state & need != need {
                    continue;
                }
                let next = state | bit(eff);
                let total = cost + u64::from(costs[a]);
                if total < best[next as usize] {
                    best[next as usize] = total;
                    queue.push((Reverse(total), next));
                }
            }
        }
        None
    }

    /// On random small tasks, with extra initial facts, lowered costs and
    /// disjunctive goals: dead exactly when the relaxed task is unsolvable,
    /// never above h+, the cuts are a cost partition and each is a
    /// landmark. Repeated calls agree.
    #[test]
    fn random_tasks_stay_below_h_plus() {
        let mut seed = 0x9E3779B97F4A7C15u64;
        let mut rand = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        let mut positive = 0;
        for _ in 0..4000 {
            let num_facts = 3 + rand(8);
            let num_actions = 1 + rand(12);
            let mut spec = Vec::new();
            let mut costs = Vec::new();
            for _ in 0..num_actions {
                let mut pre: Vec<usize> = (0..rand(3)).map(|_| rand(num_facts)).collect();
                pre.sort_unstable();
                pre.dedup();
                let mut eff: Vec<usize> = (0..1 + rand(2)).map(|_| rand(num_facts)).collect();
                eff.sort_unstable();
                eff.dedup();
                spec.push((pre, eff));
                costs.push([0, 1, 1, 2, 3, 60][rand(6)]);
            }
            let mut initial: Vec<usize> = (0..rand(3)).map(|_| rand(num_facts)).collect();
            initial.sort_unstable();
            initial.dedup();
            let goals: Vec<Vec<usize>> = (0..1 + rand(3))
                .map(|_| (0..1 + rand(2)).map(|_| rand(num_facts)).collect())
                .collect();
            let members: Vec<usize> = goals.iter().flatten().copied().collect();
            let ends: Vec<usize> = goals
                .iter()
                .scan(0, |end, g| {
                    *end += g.len();
                    Some(*end)
                })
                .collect();
            let extra: Vec<usize> = (0..rand(3)).map(|_| rand(num_facts)).collect();
            let mut lowered = costs.clone();
            let mut decreases = Vec::new();
            for _ in 0..rand(4) {
                let action = rand(num_actions);
                lowered[action] /= 2;
                decreases.push((action, lowered[action]));
            }
            let task = FdLmCut::new(num_facts, &spec, &costs, &initial, 1);
            let more: Vec<usize> = initial.iter().chain(&extra).copied().collect();
            let exact = h_plus(num_facts, &spec, &lowered, &more, &goals);
            let result = task.evaluate(&extra, &decreases, &members, &ends);
            assert_eq!(
                result.is_some(),
                exact.is_some(),
                "{spec:?} {costs:?} {initial:?} {goals:?}"
            );
            let (Some(result), Some(exact)) = (result, exact) else {
                continue;
            };
            assert!(
                result.value <= exact,
                "LM-cut {} > h+ {exact}: {spec:?} {lowered:?} {more:?} {goals:?}",
                result.value
            );
            assert_eq!(
                task.evaluate(&extra, &decreases, &members, &ends).as_ref(),
                Some(&result)
            );
            assert_eq!(
                result.cuts.iter().map(|c| u64::from(c.weight)).sum::<u64>(),
                result.value
            );
            for (a, &cost) in lowered.iter().enumerate() {
                let used: u32 = result
                    .cuts
                    .iter()
                    .filter(|c| c.operators.contains(&a))
                    .map(|c| c.weight)
                    .sum();
                assert!(used <= cost);
            }
            for cut in &result.cuts {
                let kept: Vec<(Vec<usize>, Vec<usize>)> = spec
                    .iter()
                    .enumerate()
                    .filter(|(a, _)| !cut.operators.contains(a))
                    .map(|(_, x)| x.clone())
                    .collect();
                let kept_costs: Vec<u32> = (0..spec.len())
                    .filter(|a| !cut.operators.contains(a))
                    .map(|a| lowered[a])
                    .collect();
                assert!(
                    h_plus(num_facts, &kept, &kept_costs, &more, &goals).is_none(),
                    "cut is not a landmark"
                );
            }
            positive += usize::from(exact > 0);
        }
        assert!(positive > 500, "{positive}");
    }

    /// The fast routine finds the same value and cuts, in the same order,
    /// as the from-scratch port on random tasks, over a sequence of calls on
    /// one instance (whose queue may switch to a heap on the way: some
    /// costs are at least 100).
    #[test]
    fn fast_routine_equals_from_scratch() {
        let mut seed = 0x2545F4914F6CDD1Du64;
        let mut rand = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        let mut heaps = 0;
        let mut positive = 0;
        let mut checked = 0;
        for _ in 0..3000 {
            let num_facts = 3 + rand(14);
            let num_actions = 1 + rand(24);
            let mut spec = Vec::new();
            let mut costs = Vec::new();
            for _ in 0..num_actions {
                let mut pre: Vec<usize> = (0..rand(4)).map(|_| rand(num_facts)).collect();
                pre.sort_unstable();
                pre.dedup();
                // FD's precondition order is not sorted.
                if rand(2) == 0 {
                    pre.reverse();
                }
                let mut eff: Vec<usize> = (0..1 + rand(3)).map(|_| rand(num_facts)).collect();
                if rand(20) != 0 {
                    eff.sort_unstable();
                    eff.dedup();
                }
                spec.push((pre, eff));
                costs.push([0, 1, 1, 1, 2, 3, 60, 150][rand(8)]);
            }
            let initial: Vec<usize> = (0..1 + rand(3)).map(|_| rand(num_facts)).collect();
            let mut task = FdLmCut::new(num_facts, &spec, &costs, &initial, 1);
            // A repeated effect leaves the reference alone in charge.
            if task.mode == Mode::Scratch {
                continue;
            }
            task.mode = Mode::Check;
            checked += 1;
            for _ in 0..12 {
                let goals: Vec<Vec<usize>> = (0..1 + rand(4))
                    .map(|_| {
                        (0..1 + rand(3) * rand(2))
                            .map(|_| rand(num_facts))
                            .collect()
                    })
                    .collect();
                let members: Vec<usize> = goals.iter().flatten().copied().collect();
                let ends: Vec<usize> = goals
                    .iter()
                    .scan(0, |end, g| {
                        *end += g.len();
                        Some(*end)
                    })
                    .collect();
                let extra: Vec<usize> = (0..rand(3)).map(|_| rand(num_facts)).collect();
                let decreases: Vec<(usize, u32)> = (0..rand(5))
                    .map(|_| (rand(num_actions), [0, 0, 1, 30][rand(4)]))
                    .collect();
                // The comparison is inside (check mode panics on a difference).
                let result = task.evaluate(&extra, &decreases, &members, &ends);
                assert_eq!(
                    task.evaluate_value(&extra, &decreases, &members, &ends),
                    result.as_ref().map(|r| r.value)
                );
                positive += usize::from(result.is_some_and(|r| r.value > 0));
            }
            heaps += usize::from(task.heap_evaluations() > 0);
        }
        assert!(checked > 1500, "{checked}");
        assert!(positive > 5000, "{positive}");
        assert!(heaps > 10, "{heaps}");
    }

    /// The queue pops the newest entry of the lowest key, and becomes a heap
    /// once a key of at least 100 exceeds the pushes so far.
    #[test]
    fn queue_is_lifo_within_a_bucket_and_switches_like_fd() {
        let mut q = FdQueue::new(1);
        for (k, v) in [(1, 10), (0, 20), (1, 30), (0, 40)] {
            q.push(k, v);
        }
        let order: Vec<(u32, u32)> = std::iter::from_fn(|| q.pop()).collect();
        assert_eq!(order, vec![(0, 40), (0, 20), (1, 30), (1, 10)]);
        q.clear();
        q.push(5, 1);
        q.push(150, 2);
        assert!(q.heap.is_some());
        q.push(3, 3);
        assert_eq!(q.pop(), Some((3, 3)));
    }
}
