//! Native landmark-cut evaluation over a delete-relaxed finite-domain task.
//!
//! Facts are propositionized finite-domain equalities. Different values of one
//! SAS+ variable may therefore coexist in the relaxed fact set, as usual for
//! delete-relaxation heuristics. The evaluator accepts node-specific initial
//! facts and goals so one preprocessed operator graph can serve every POCL node.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, VecDeque};

use thiserror::Error;

use crate::fdr::{Fact, Task};

/// Experiment (`POTOROO_LMCUT_LASTGOAL=1`): among maximum-cost goals pick
/// the last, not the first. Any choice is a valid LM-cut.
fn last_goal_tie() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var("POTOROO_LMCUT_LASTGOAL").is_ok_and(|v| v == "1"))
}
use crate::params::ActionCost;

/// `POTOROO_LMCUT_FD=2` (off by default): Fast Downward's zero-cost
/// tie-breaking inside the incremental routine. The goal is the first
/// maximum-cost goal (in fact order) without a zero-cost achiever, and each
/// zero-cost achiever met while marking the goal plateau first moves its
/// supporter to the first equally dear precondition that has no zero-cost
/// achiever or is already in the zone (`break_supporter_ties`). Any
/// supporter choice gives a valid LM-cut. `=1` is the exact port
/// ([`crate::lmcut_fd`]).
fn fd_rules() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var("POTOROO_LMCUT_FD").is_ok_and(|v| v == "2"))
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub(crate) enum BuildError {
    #[error(
        "operator `{operator}` has conditional effects, which native LM-cut does not yet support"
    )]
    ConditionalEffects { operator: String },
    #[error("operator `{operator}` cost {cost} exceeds native LM-cut's u32 range")]
    ActionCostTooLarge { operator: String, cost: usize },
    #[error("LM-cut action references fact {fact}, but the task has only {num_facts} facts")]
    InvalidFact { fact: usize, num_facts: usize },
}

#[derive(Debug, Clone)]
pub(crate) struct RelaxedAction {
    preconditions: Vec<usize>,
    effects: Vec<usize>,
    cost: u32,
}

impl RelaxedAction {
    pub(crate) fn new(preconditions: Vec<usize>, effects: Vec<usize>, cost: u32) -> Self {
        RelaxedAction {
            preconditions,
            effects,
            cost,
        }
    }
}

const UNREACHED: u32 = u32::MAX;

/// One landmark found by LM-cut and the cost it was charged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Cut {
    pub operators: Vec<usize>,
    pub weight: u32,
}

/// The value of an LM-cut run and its cuts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CutResult {
    pub value: u64,
    pub cuts: Vec<Cut>,
}

const NO_SUPPORTER: u32 = u32::MAX;

/// h_max state for one base initial state and cost function, with a log of
/// what an evaluation changed so that it can be undone.
pub(crate) struct Workspace {
    initial: Vec<usize>,
    fact_costs: Vec<u32>,
    /// Each action's selected maximum-cost precondition; `NO_SUPPORTER` for
    /// an action without preconditions or one never reached.
    supporters: Vec<u32>,
    supporter_costs: Vec<u32>,
    reached: Vec<bool>,
    residual: Vec<u32>,
    /// Marks of the current round: an entry equal to `round` is set.
    goal_zone: Vec<u32>,
    before: Vec<u32>,
    /// Actions with an effect in the current round's goal zone.
    touches_goal: Vec<u32>,
    round: u32,
    /// Overwritten values, newest last.
    fact_log: Vec<(u32, u32)>,
    supporter_log: Vec<(u32, u32, u32)>,
    cost_log: Vec<(u32, u32)>,
    plateau: Vec<usize>,
    queue: Vec<usize>,
    /// Min-heap of `cost << 32 | fact`: cost first, then fact index.
    heap: BinaryHeap<Reverse<u64>>,
    /// Per fact, a doubly linked list of the actions it supports (`NIL`
    /// ends a list), kept in step with `supporters`, so that the
    /// justification graph's out-edges need not be found by scanning every
    /// action a fact is a precondition of.
    child_head: Vec<u32>,
    child_next: Vec<u32>,
    child_prev: Vec<u32>,
}

const NIL: u32 = u32::MAX;

/// Moves `action` from `old`'s child list to `supporter`'s.
#[inline]
fn relink(
    child_head: &mut [u32],
    child_next: &mut [u32],
    child_prev: &mut [u32],
    old: u32,
    action: u32,
    supporter: u32,
) {
    let a = action as usize;
    let (prev, next) = (child_prev[a], child_next[a]);
    if prev == NIL {
        child_head[old as usize] = next;
    } else {
        child_next[prev as usize] = next;
    }
    if next != NIL {
        child_prev[next as usize] = prev;
    }
    let head = child_head[supporter as usize];
    child_prev[a] = NIL;
    child_next[a] = head;
    if head != NIL {
        child_prev[head as usize] = action;
    }
    child_head[supporter as usize] = action;
}

impl Workspace {
    /// Lowers a fact's cost and queues it for propagation.
    fn lower(&mut self, fact: usize, cost: u32) {
        if cost < self.fact_costs[fact] {
            self.fact_log.push((fact as u32, self.fact_costs[fact]));
            self.fact_costs[fact] = cost;
            self.heap
                .push(Reverse((u64::from(cost) << 32) | fact as u64));
        }
    }

    /// Undoes every logged change, newest first.
    fn restore(&mut self) {
        while let Some((fact, cost)) = self.fact_log.pop() {
            self.fact_costs[fact as usize] = cost;
        }
        while let Some((action, supporter, cost)) = self.supporter_log.pop() {
            let current = self.supporters[action as usize];
            if current != supporter {
                relink(
                    &mut self.child_head,
                    &mut self.child_next,
                    &mut self.child_prev,
                    current,
                    action,
                    supporter,
                );
                self.supporters[action as usize] = supporter;
            }
            self.supporter_costs[action as usize] = cost;
        }
        while let Some((action, cost)) = self.cost_log.pop() {
            self.residual[action as usize] = cost;
        }
        self.heap.clear();
    }
}

/// A preprocessed relaxed operator graph. Initial facts and goals are supplied
/// to [`evaluate`](Self::evaluate), allowing a single graph to serve all nodes.
#[derive(Debug, Clone)]
pub(crate) struct RelaxedTask {
    num_facts: usize,
    actions: Vec<RelaxedAction>,
    precondition_of: Vec<Vec<usize>>,
    effect_of: Vec<Vec<usize>>,
    no_preconditions: Vec<usize>,
    /// Flat copies of the graph for the incremental routine.
    csr: Csr,
}

/// The relaxed operator graph as compressed rows: row `i` of `(start,
/// items)` is `items[start[i]..start[i + 1]]`, in the order of the nested
/// vectors it copies.
#[derive(Debug, Clone, Default)]
struct Csr {
    pre_start: Vec<u32>,
    pre: Vec<u32>,
    eff_start: Vec<u32>,
    eff: Vec<u32>,
    pre_of_start: Vec<u32>,
    pre_of: Vec<u32>,
    eff_of_start: Vec<u32>,
    eff_of: Vec<u32>,
    no_pre: Vec<u32>,
}

fn flatten<'a>(rows: impl Iterator<Item = &'a [usize]>) -> (Vec<u32>, Vec<u32>) {
    let mut start = vec![0u32];
    let mut items = Vec::new();
    for row in rows {
        items.extend(row.iter().map(|&x| x as u32));
        start.push(u32::try_from(items.len()).expect("graph fits u32 indices"));
    }
    (start, items)
}

impl Csr {
    #[inline(always)]
    fn row<'a>(start: &[u32], items: &'a [u32], i: usize) -> &'a [u32] {
        &items[start[i] as usize..start[i + 1] as usize]
    }
    #[inline(always)]
    fn eff(&self, action: usize) -> &[u32] {
        Self::row(&self.eff_start, &self.eff, action)
    }
    #[inline(always)]
    fn eff_of(&self, fact: usize) -> &[u32] {
        Self::row(&self.eff_of_start, &self.eff_of, fact)
    }
}

impl RelaxedTask {
    pub(crate) fn new(
        num_facts: usize,
        mut actions: Vec<RelaxedAction>,
    ) -> Result<Self, BuildError> {
        let mut precondition_of = vec![Vec::new(); num_facts];
        let mut effect_of = vec![Vec::new(); num_facts];
        let mut no_preconditions = Vec::new();

        for (action_id, action) in actions.iter_mut().enumerate() {
            action.preconditions.sort_unstable();
            action.preconditions.dedup();
            action.effects.sort_unstable();
            action.effects.dedup();

            for &fact in action.preconditions.iter().chain(&action.effects) {
                if fact >= num_facts {
                    return Err(BuildError::InvalidFact { fact, num_facts });
                }
            }
            if action.preconditions.is_empty() {
                no_preconditions.push(action_id);
            } else {
                for &fact in &action.preconditions {
                    precondition_of[fact].push(action_id);
                }
            }
            for &fact in &action.effects {
                effect_of[fact].push(action_id);
            }
        }

        let (pre_start, pre) = flatten(actions.iter().map(|a| a.preconditions.as_slice()));
        let (eff_start, eff) = flatten(actions.iter().map(|a| a.effects.as_slice()));
        let (pre_of_start, pre_of) = flatten(precondition_of.iter().map(Vec::as_slice));
        let (eff_of_start, eff_of) = flatten(effect_of.iter().map(Vec::as_slice));
        let csr = Csr {
            pre_start,
            pre,
            eff_start,
            eff,
            pre_of_start,
            pre_of,
            eff_of_start,
            eff_of,
            no_pre: no_preconditions.iter().map(|&a| a as u32).collect(),
        };
        Ok(RelaxedTask {
            csr,
            num_facts,
            actions,
            precondition_of,
            effect_of,
            no_preconditions,
        })
    }

    /// Evaluates LM-cut. `None` denotes a relaxed-unreachable goal.
    /// Finite numeric costs saturate at u32::MAX without losing reachability.
    pub(crate) fn evaluate(&self, initial: &[usize], goals: &[usize]) -> Option<u32> {
        if goals.is_empty() {
            return Some(0);
        }
        if initial
            .iter()
            .chain(goals)
            .any(|&fact| fact >= self.num_facts)
        {
            return None;
        }

        let mut residual_costs = self
            .actions
            .iter()
            .map(|action| action.cost)
            .collect::<Vec<_>>();
        let mut total = 0u32;

        loop {
            let hmax = self.hmax(initial, &residual_costs);
            let mut goal_supporter = None;
            let mut goal_cost = 0u32;
            for &goal in goals {
                let cost = hmax.fact_costs[goal]?;
                if goal_supporter.is_none() || cost > goal_cost {
                    goal_supporter = Some(goal);
                    goal_cost = cost;
                }
            }
            if goal_cost == 0 {
                return Some(total);
            }

            // The artificial zero-cost goal action selects one maximum-cost
            // goal as its h_max supporter. Follow zero-cost achievers backwards
            // to obtain the complete goal plateau.
            let mut goal_zone = vec![false; self.num_facts];
            let mut plateau = vec![goal_supporter.expect("non-empty goals have a supporter")];
            while let Some(fact) = plateau.pop() {
                if goal_zone[fact] {
                    continue;
                }
                goal_zone[fact] = true;
                for &action_id in &self.effect_of[fact] {
                    if residual_costs[action_id] != 0 || !hmax.reached[action_id] {
                        continue;
                    }
                    if let Some(supporter) = hmax.supporters[action_id] {
                        if !goal_zone[supporter] {
                            plateau.push(supporter);
                        }
                    }
                }
            }

            // Explore the justification graph from the relaxed initial state.
            // An action enters the cut when its selected h_max-support edge
            // crosses from the before-goal region into the goal plateau.
            let start = self.num_facts;
            let mut before = vec![false; self.num_facts + 1];
            let mut queue = Vec::with_capacity(self.num_facts + 1);
            before[start] = true;
            queue.push(start);
            for &fact in initial {
                if !goal_zone[fact] && !before[fact] {
                    before[fact] = true;
                    queue.push(fact);
                }
            }

            let mut in_cut = vec![false; self.actions.len()];
            let mut cut = Vec::new();
            while let Some(node) = queue.pop() {
                let action_ids: &[usize] = if node == start {
                    &self.no_preconditions
                } else {
                    &self.precondition_of[node]
                };
                for &action_id in action_ids {
                    let selected = match hmax.supporters[action_id] {
                        Some(supporter) => supporter == node,
                        None => node == start && hmax.reached[action_id],
                    };
                    if !selected {
                        continue;
                    }
                    if self.actions[action_id]
                        .effects
                        .iter()
                        .any(|&effect| goal_zone[effect])
                    {
                        if residual_costs[action_id] > 0 && !in_cut[action_id] {
                            in_cut[action_id] = true;
                            cut.push(action_id);
                        }
                        continue;
                    }
                    for &effect in &self.actions[action_id].effects {
                        if !before[effect] {
                            before[effect] = true;
                            queue.push(effect);
                        }
                    }
                }
            }

            let cut_cost = cut
                .iter()
                .map(|&action_id| residual_costs[action_id])
                .min()?;
            if cut_cost == 0 {
                return None;
            }
            total = total.saturating_add(cut_cost);
            for action_id in cut {
                residual_costs[action_id] -= cut_cost;
            }
        }
    }

    /// h_max and its supporters from `initial` under `costs`: the state
    /// every [`RelaxedTask::evaluate_in`] call starts from and restores.
    pub(crate) fn workspace(&self, initial: &[usize], costs: &[u32]) -> Workspace {
        assert_eq!(costs.len(), self.actions.len());
        let hmax = self.hmax(initial, costs);
        let supporter_costs = hmax
            .supporters
            .iter()
            .map(|supporter| supporter.map_or(0, |fact| hmax.fact_costs[fact].unwrap_or(UNREACHED)))
            .collect();
        let mut child_head = vec![NIL; self.num_facts];
        let mut child_next = vec![NIL; self.actions.len()];
        let mut child_prev = vec![NIL; self.actions.len()];
        for (action, supporter) in hmax.supporters.iter().enumerate() {
            if let Some(fact) = *supporter {
                let head = child_head[fact];
                child_next[action] = head;
                if head != NIL {
                    child_prev[head as usize] = action as u32;
                }
                child_head[fact] = action as u32;
            }
        }
        Workspace {
            child_head,
            child_next,
            child_prev,
            initial: initial.to_vec(),
            supporters: hmax
                .supporters
                .iter()
                .map(|supporter| supporter.map_or(NO_SUPPORTER, |fact| fact as u32))
                .collect(),
            supporter_costs,
            fact_costs: hmax
                .fact_costs
                .iter()
                .map(|cost| cost.unwrap_or(UNREACHED))
                .collect(),
            reached: hmax.reached,
            residual: costs.to_vec(),
            goal_zone: vec![0; self.num_facts],
            before: vec![0; self.num_facts + 1],
            touches_goal: vec![0; self.actions.len()],
            round: 0,
            fact_log: Vec::new(),
            supporter_log: Vec::new(),
            cost_log: Vec::new(),
            plateau: Vec::new(),
            queue: Vec::new(),
            heap: BinaryHeap::new(),
        }
    }

    /// Whether the base's costs fit: no reached action's cost on top of its
    /// supporter reaches `u32::MAX`, the mark for an unreachable fact. Costs
    /// only fall from the base, so a base in range stays in range.
    pub(crate) fn in_range(&self, workspace: &Workspace) -> bool {
        (0..self.actions.len()).all(|action_id| {
            !workspace.reached[action_id]
                || workspace.supporter_costs[action_id]
                    .checked_add(workspace.residual[action_id])
                    .is_some_and(|cost| cost < UNREACHED)
        })
    }

    /// LM-cut from the workspace's base, with `extra_initial` facts also
    /// true and the costs in `decreases` (action, cost; each at most the
    /// base cost) in place of the base costs. Goal `i` is the disjunction
    /// `members[ends[i - 1]..ends[i]]`. The workspace is restored before
    /// returning, so a call costs what it touches, not the task's size
    /// (unless an extra fact is unreachable from the base, which forces a
    /// fresh h_max).
    ///
    /// Both changes only lower h_max, which is then maintained as each cut
    /// lowers costs further (Helmert & Domshlak's incremental exploration):
    /// a fact's cost only falls, an action's supporter cost changes only
    /// when its supporter's does, and its supporter is then re-chosen as a
    /// maximum-cost precondition. Any such choice is a valid LM-cut.
    pub(crate) fn evaluate_in(
        &self,
        workspace: &mut Workspace,
        extra_initial: &[usize],
        decreases: &[(usize, u32)],
        members: &[usize],
        ends: &[usize],
    ) -> Option<CutResult> {
        if ends.is_empty() {
            return Some(CutResult {
                value: 0,
                cuts: Vec::new(),
            });
        }
        if extra_initial
            .iter()
            .chain(members)
            .any(|&fact| fact >= self.num_facts)
        {
            return None;
        }
        // Lowering costs cannot make an action newly applicable, so the
        // incremental update needs every extra fact to be reachable from
        // the base already. Otherwise start afresh from the larger state.
        if extra_initial
            .iter()
            .any(|&fact| workspace.fact_costs[fact] == UNREACHED)
        {
            let mut initial = workspace.initial.clone();
            initial.extend_from_slice(extra_initial);
            let mut costs = workspace.residual.clone();
            for &(action_id, cost) in decreases {
                costs[action_id] = costs[action_id].min(cost);
            }
            let mut fresh = self.workspace(&initial, &costs);
            return self.cut_rounds(&mut fresh, &[], members, ends);
        }
        let ws = workspace;
        ws.heap.clear();
        for &fact in extra_initial {
            ws.lower(fact, 0);
        }
        for &(action_id, cost) in decreases {
            debug_assert!(cost <= ws.residual[action_id]);
            if cost >= ws.residual[action_id] {
                continue;
            }
            ws.cost_log.push((action_id as u32, ws.residual[action_id]));
            ws.residual[action_id] = cost;
            if ws.reached[action_id] {
                let target = ws.supporter_costs[action_id].saturating_add(cost);
                for &effect in self.csr.eff(action_id) {
                    ws.lower(effect as usize, target);
                }
            }
        }
        self.propagate(ws);
        let result = self.cut_rounds(ws, extra_initial, members, ends);
        ws.restore();
        result
    }

    /// Propagates lowered fact costs to the actions they support.
    fn propagate(&self, ws: &mut Workspace) {
        let csr = &self.csr;
        let Workspace {
            fact_costs,
            supporters,
            supporter_costs,
            residual,
            fact_log,
            supporter_log,
            heap,
            child_head,
            child_next,
            child_prev,
            ..
        } = ws;
        // Slices, so that the loops below need not reload vector headers.
        let fact_costs = &mut fact_costs[..];
        let supporters = &mut supporters[..];
        let supporter_costs = &mut supporter_costs[..];
        let residual = &residual[..];
        let child_head = &mut child_head[..];
        let child_next = &mut child_next[..];
        let child_prev = &mut child_prev[..];
        let (pre_start, pre) = (&csr.pre_start[..], &csr.pre[..]);
        let (eff_start, eff) = (&csr.eff_start[..], &csr.eff[..]);
        let (pre_of_start, pre_of) = (&csr.pre_of_start[..], &csr.pre_of[..]);
        while let Some(Reverse(key)) = heap.pop() {
            let popped_cost = (key >> 32) as u32;
            let fact = key as u32;
            if popped_cost != fact_costs[fact as usize] {
                continue;
            }
            for &action in Csr::row(pre_of_start, pre_of, fact as usize) {
                let action_id = action as usize;
                let old_cost = supporter_costs[action_id];
                if supporters[action_id] != fact || old_cost <= popped_cost {
                    continue;
                }
                // The last maximum-cost precondition, as `max_by_key` picks.
                let preconditions = Csr::row(pre_start, pre, action_id);
                let mut supporter = preconditions[0];
                let mut supporter_cost = fact_costs[supporter as usize];
                for &precondition in &preconditions[1..] {
                    let cost = fact_costs[precondition as usize];
                    if cost >= supporter_cost {
                        supporter = precondition;
                        supporter_cost = cost;
                    }
                }
                supporter_log.push((action, fact, old_cost));
                if supporter != fact {
                    relink(child_head, child_next, child_prev, fact, action, supporter);
                    supporters[action_id] = supporter;
                }
                if supporter_cost == old_cost {
                    continue;
                }
                supporter_costs[action_id] = supporter_cost;
                let target = supporter_cost.saturating_add(residual[action_id]);
                for &effect in Csr::row(eff_start, eff, action_id) {
                    let effect = effect as usize;
                    if target < fact_costs[effect] {
                        fact_log.push((effect as u32, fact_costs[effect]));
                        fact_costs[effect] = target;
                        heap.push(Reverse((u64::from(target) << 32) | effect as u64));
                    }
                }
            }
        }
    }

    fn no_zero_cost_achiever(&self, ws: &Workspace, fact: usize) -> bool {
        self.csr
            .eff_of(fact)
            .iter()
            .all(|&a| ws.residual[a as usize] != 0)
    }

    /// FD's `break_supporter_ties` for a reached zero-cost action: move its
    /// supporter to the first equally dear precondition that has no
    /// zero-cost achiever or is in this round's goal zone. Logged, so that
    /// [`Workspace::restore`] undoes it.
    fn break_supporter_ties(&self, ws: &mut Workspace, action_id: usize, round: u32) {
        let current = ws.supporters[action_id];
        if current == NO_SUPPORTER {
            return;
        }
        let target = ws.supporter_costs[action_id];
        for &pre in Csr::row(&self.csr.pre_start, &self.csr.pre, action_id) {
            let pre_fact = pre as usize;
            if ws.fact_costs[pre_fact] != target {
                continue;
            }
            if ws.goal_zone[pre_fact] == round || self.no_zero_cost_achiever(ws, pre_fact) {
                if pre != current {
                    ws.supporter_log.push((action_id as u32, current, target));
                    relink(
                        &mut ws.child_head,
                        &mut ws.child_next,
                        &mut ws.child_prev,
                        current,
                        action_id as u32,
                        pre,
                    );
                    ws.supporters[action_id] = pre;
                }
                return;
            }
        }
    }

    fn cut_rounds(
        &self,
        ws: &mut Workspace,
        extra_initial: &[usize],
        members: &[usize],
        ends: &[usize],
    ) -> Option<CutResult> {
        let mut cuts = Vec::new();
        let mut total = 0u64;
        let start = self.num_facts;
        loop {
            if ws.round == u32::MAX {
                ws.goal_zone.fill(0);
                ws.before.fill(0);
                ws.touches_goal.fill(0);
                ws.round = 0;
            }
            ws.round += 1;
            let round = ws.round;
            let mut selected_goal = 0..0;
            let mut goal_cost = 0u32;
            let mut begin = 0;
            for (index, &end) in ends.iter().enumerate() {
                let cost = members[begin..end]
                    .iter()
                    .map(|&fact| ws.fact_costs[fact])
                    .min()
                    .unwrap_or(UNREACHED);
                if cost == UNREACHED {
                    return None;
                }
                if index == 0 || cost > goal_cost || (cost == goal_cost && last_goal_tie()) {
                    selected_goal = begin..end;
                    goal_cost = cost;
                }
                begin = end;
            }
            if goal_cost == 0 {
                return Some(CutResult { value: total, cuts });
            }
            if fd_rules() {
                // The first maximum-cost single goal, in fact order, with no
                // zero-cost achiever (FD's border detection on the goal
                // operator); otherwise keep the choice above.
                let mut best: Option<usize> = None;
                let mut begin = 0;
                for &end in ends {
                    if end == begin + 1 {
                        let fact = members[begin];
                        if ws.fact_costs[fact] == goal_cost
                            && best.is_none_or(|b| fact < members[b])
                            && self.no_zero_cost_achiever(ws, fact)
                        {
                            best = Some(begin);
                        }
                    }
                    begin = end;
                }
                if let Some(b) = best {
                    selected_goal = b..b + 1;
                }
            }

            // The artificial zero-cost goal action selects one maximum-cost
            // goal as its h_max supporter; every reached member of that
            // disjunction supports its artificial goal fact through a
            // zero-cost unit action. Follow zero-cost achievers backwards
            // to obtain the complete goal plateau.
            ws.plateau.clear();
            for &fact in &members[selected_goal] {
                if ws.fact_costs[fact] != UNREACHED {
                    ws.plateau.push(fact);
                }
            }
            while let Some(fact) = ws.plateau.pop() {
                if ws.goal_zone[fact] == round {
                    continue;
                }
                ws.goal_zone[fact] = round;
                for &action_id in self.csr.eff_of(fact) {
                    let action_id = action_id as usize;
                    ws.touches_goal[action_id] = round;
                    if ws.residual[action_id] != 0 || !ws.reached[action_id] {
                        continue;
                    }
                    if fd_rules() {
                        self.break_supporter_ties(ws, action_id, round);
                    }
                    let supporter = ws.supporters[action_id];
                    if supporter != NO_SUPPORTER && ws.goal_zone[supporter as usize] != round {
                        ws.plateau.push(supporter as usize);
                    }
                }
            }

            // Explore the justification graph from the relaxed initial state.
            // An action enters the cut when its selected h_max-support edge
            // crosses from the before-goal region into the goal plateau.
            let mut cut = Vec::new();
            {
                let Workspace {
                    initial,
                    before,
                    goal_zone,
                    queue,
                    reached,
                    touches_goal,
                    residual,
                    child_head,
                    child_next,
                    ..
                } = &mut *ws;
                let before = &mut before[..];
                let goal_zone = &goal_zone[..];
                let reached = &reached[..];
                let touches_goal = &touches_goal[..];
                let residual = &residual[..];
                let child_head = &child_head[..];
                let child_next = &child_next[..];
                let (eff_start, eff) = (&self.csr.eff_start[..], &self.csr.eff[..]);
                queue.clear();
                before[start] = round;
                queue.push(start);
                for index in 0..initial.len() + extra_initial.len() {
                    let fact = match initial.get(index) {
                        Some(&fact) => fact,
                        None => extra_initial[index - initial.len()],
                    };
                    if goal_zone[fact] != round && before[fact] != round {
                        before[fact] = round;
                        queue.push(fact);
                    }
                }

                while let Some(node) = queue.pop() {
                    // The actions whose selected support edge leaves `node`.
                    let mut next_child = NIL;
                    let mut roots = [].iter();
                    if node == start {
                        roots = self.csr.no_pre.iter();
                    } else {
                        next_child = child_head[node];
                    }
                    loop {
                        let action_id = if let Some(&action) = roots.next() {
                            if !reached[action as usize] {
                                continue;
                            }
                            action as usize
                        } else if next_child != NIL {
                            let action = next_child as usize;
                            next_child = child_next[action];
                            action
                        } else {
                            break;
                        };
                        // Each action is reached once per round, through
                        // its one selected support edge.
                        if touches_goal[action_id] == round {
                            if residual[action_id] > 0 {
                                cut.push(action_id);
                            }
                            continue;
                        }
                        for &effect in Csr::row(eff_start, eff, action_id) {
                            let effect = effect as usize;
                            if before[effect] != round {
                                before[effect] = round;
                                queue.push(effect);
                            }
                        }
                    }
                }
            }

            // The goal's h_max is positive and finite, so no initial fact is
            // in the goal zone and the first action crossing into it on an
            // h_max path has positive cost (a free one would have pulled its
            // supporter into the zone): the cut is never empty. Returning
            // "unreachable" here instead would silently kill a solvable node.
            let cut_cost = cut
                .iter()
                .map(|&action_id| ws.residual[action_id])
                .min()
                .expect("a positive finite goal cost has a non-empty cut");
            debug_assert!(cut_cost > 0);
            total += u64::from(cut_cost);
            ws.heap.clear();
            for &action_id in &cut {
                ws.cost_log.push((action_id as u32, ws.residual[action_id]));
                ws.residual[action_id] -= cut_cost;
                let target = ws.supporter_costs[action_id].saturating_add(ws.residual[action_id]);
                for &effect in self.csr.eff(action_id) {
                    ws.lower(effect as usize, target);
                }
            }
            self.propagate(ws);
            cuts.push(Cut {
                operators: cut,
                weight: cut_cost,
            });
        }
    }

    fn hmax(&self, initial: &[usize], residual_costs: &[u32]) -> HMaxValues {
        // Preserve finite reachability even if path costs saturate.
        let mut fact_costs = vec![None; self.num_facts];
        let mut unsatisfied = self
            .actions
            .iter()
            .map(|action| action.preconditions.len())
            .collect::<Vec<_>>();
        let mut supporters = vec![None; self.actions.len()];
        let mut reached = vec![false; self.actions.len()];
        let mut queue = BinaryHeap::new();

        let enqueue =
            |fact: usize,
             cost: u32,
             fact_costs: &mut [Option<u32>],
             queue: &mut BinaryHeap<(Reverse<u32>, Reverse<usize>)>| {
                if fact_costs[fact].is_none_or(|old| cost < old) {
                    fact_costs[fact] = Some(cost);
                    queue.push((Reverse(cost), Reverse(fact)));
                }
            };

        for &fact in initial {
            enqueue(fact, 0, &mut fact_costs, &mut queue);
        }
        for &action_id in &self.no_preconditions {
            reached[action_id] = true;
            let target = residual_costs[action_id];
            for &effect in &self.actions[action_id].effects {
                enqueue(effect, target, &mut fact_costs, &mut queue);
            }
        }

        while let Some((Reverse(popped_cost), Reverse(fact))) = queue.pop() {
            if Some(popped_cost) != fact_costs[fact] {
                continue;
            }
            for &action_id in &self.precondition_of[fact] {
                debug_assert!(unsatisfied[action_id] > 0);
                unsatisfied[action_id] -= 1;
                if unsatisfied[action_id] != 0 {
                    continue;
                }
                reached[action_id] = true;
                supporters[action_id] = Some(fact);
                let target = popped_cost.saturating_add(residual_costs[action_id]);
                for &effect in &self.actions[action_id].effects {
                    enqueue(effect, target, &mut fact_costs, &mut queue);
                }
            }
        }

        HMaxValues {
            fact_costs,
            supporters,
            reached,
        }
    }
}

struct HMaxValues {
    fact_costs: Vec<Option<u32>>,
    supporters: Vec<Option<usize>>,
    reached: Vec<bool>,
}

/// FDR-specific adapter used by ground POCL search. It propositionizes each
/// finite-domain equality while retaining multi-effect action labels.
pub(crate) struct FdrLmCut {
    relaxation: RelaxedTask,
    offsets: Vec<usize>,
    initial: Vec<usize>,
    /// The first relaxed actions are the task's operators, in order.
    num_operators: usize,
    /// h_max from the task's initial state, which every evaluation starts
    /// from and restores, and reused buffers. `None` when the costs do not
    /// fit the incremental routine's range.
    scratch: std::cell::RefCell<Option<Scratch>>,
    /// Committed steps contribute free effects rather than free actions
    /// (`POTOROO_LMCUTR_EFFECTS=1`): the weaker relaxation, for comparison.
    free_effects: bool,
    /// Token landmarks (`POTOROO_LMCUTR_TOKENS=0` disables them).
    tokens: bool,
    /// Operator -> the facts it requires and overwrites.
    consumes: Vec<Vec<u32>>,
    /// Fact -> the operators that write it.
    producers: Vec<Vec<u32>>,
    /// Fact -> `[initially true] - [a goal]`.
    slack: Vec<i32>,
    /// Operator -> cost.
    costs: Vec<u32>,
    /// Fast Downward's LM-cut tie-breaking (`POTOROO_LMCUT_FD=1`, off by
    /// default; tasks without axioms).
    fd: Option<crate::lmcut_fd::FdLmCut>,
    evaluations: std::cell::RefCell<EvaluationCache>,
}

/// Nearby plans often ask the same question despite different causal links
/// or orderings. Keep exact ordered inputs, including repeated operators and
/// goals: tie-breaking and token demands must not be canonicalized away.
/// The keys retain no plans and their total length is bounded independently
/// of the search queue: at most 64 entries and 8192 machine words. The
/// reusable probe has the same length bound.
#[derive(Default)]
struct EvaluationCache {
    entries: VecDeque<(Box<[usize]>, Option<u32>)>,
    elements: usize,
    probe: Vec<usize>,
}

impl EvaluationCache {
    const MAX_ENTRIES: usize = 64;
    const MAX_ELEMENTS: usize = 8192;

    fn push(&mut self, value: usize) -> bool {
        if self.probe.len() == Self::MAX_ELEMENTS {
            return false;
        }
        self.probe.push(value);
        true
    }

    fn get(&mut self) -> Option<Option<u32>> {
        let index = self
            .entries
            .iter()
            .position(|(key, _)| key.as_ref() == self.probe)?;
        let entry = self.entries.remove(index).unwrap();
        let value = entry.1;
        self.entries.push_front(entry);
        Some(value)
    }

    fn insert(&mut self, value: Option<u32>) {
        while self.entries.len() == Self::MAX_ENTRIES
            || self.elements + self.probe.len() > Self::MAX_ELEMENTS
        {
            let (key, _) = self.entries.pop_back().unwrap();
            self.elements -= key.len();
        }
        let key = self.probe.clone().into_boxed_slice();
        self.elements += key.len();
        self.entries.push_front((key, value));
    }
}

struct Scratch {
    workspace: Workspace,
    extra: Vec<usize>,
    decreases: Vec<(usize, u32)>,
    members: Vec<usize>,
    ends: Vec<usize>,
    /// Per fact: committed consumers less committed producers and slack,
    /// valid for the facts in `touched`.
    need: Vec<i32>,
    demanded: Vec<bool>,
    touched: Vec<u32>,
    /// Per operator: cost left by the token landmarks, valid for `lowered`.
    residual: Vec<u32>,
    lowered: Vec<u32>,
}

impl FdrLmCut {
    pub(crate) fn new(task: &Task, action_cost: ActionCost) -> Result<Self, BuildError> {
        let mut offsets = Vec::with_capacity(task.variables.len());
        let mut num_facts = 0usize;
        for variable in &task.variables {
            offsets.push(num_facts);
            num_facts += variable.values.len();
        }
        let encode = |fact: Fact| offsets[fact.variable] + fact.value;

        let mut actions = Vec::with_capacity(task.operators.len());
        for operator in &task.operators {
            if operator
                .effects
                .iter()
                .any(|effect| !effect.conditions.is_empty())
            {
                return Err(BuildError::ConditionalEffects {
                    operator: operator.name.clone(),
                });
            }
            let resolved_cost = action_cost.resolve(operator.cost);
            let cost =
                u32::try_from(resolved_cost).map_err(|_| BuildError::ActionCostTooLarge {
                    operator: operator.name.clone(),
                    cost: resolved_cost,
                })?;
            actions.push(RelaxedAction::new(
                operator.preconditions().into_iter().map(encode).collect(),
                operator
                    .effects
                    .iter()
                    .map(|effect| encode(effect.assignment()))
                    .collect(),
                cost,
            ));
        }
        for (variable, values) in task.variables.iter().enumerate() {
            if !task.is_derived_variable(variable) {
                continue;
            }
            for value in 0..values.values.len() {
                let fact = Fact::new(variable, value);
                for support in task
                    .derived_supports(fact)
                    .expect("derived variable has support clauses")
                {
                    actions.push(RelaxedAction::new(
                        support.into_iter().map(encode).collect(),
                        vec![encode(fact)],
                        0,
                    ));
                }
            }
        }
        let initial: Vec<usize> = task
            .initial
            .iter()
            .enumerate()
            .filter(|(variable, _)| !task.is_derived_variable(*variable))
            .map(|(variable, &value)| offsets[variable] + value)
            .collect();

        let num_operators = task.operators.len();
        let costs: Vec<u32> = actions.iter().map(|action| action.cost).collect();
        // Fast Downward's order: prevail conditions, then the effects'
        // conditions; effects as listed.
        let fd =
            (std::env::var("POTOROO_LMCUT_FD").is_ok_and(|v| v == "1")
                && actions.len() == num_operators)
                .then(|| {
                    let ordered: Vec<(Vec<usize>, Vec<usize>)> =
                        task.operators
                            .iter()
                            .map(|operator| {
                                let pre =
                                    operator
                                        .prevail
                                        .iter()
                                        .copied()
                                        .chain(operator.effects.iter().filter_map(|e| {
                                            e.pre.map(|v| Fact::new(e.variable, v))
                                        }))
                                        .map(encode)
                                        .collect();
                                let eff = operator
                                    .effects
                                    .iter()
                                    .map(|e| encode(e.assignment()))
                                    .collect();
                                (pre, eff)
                            })
                            .collect();
                    crate::lmcut_fd::FdLmCut::new(num_facts, &ordered, &costs, &initial, 1)
                });
        let relaxation = RelaxedTask::new(num_facts, actions)?;
        let workspace = relaxation.workspace(&initial, &costs);
        let mut consumes = vec![Vec::new(); num_operators];
        let mut producers = vec![Vec::new(); num_facts];
        for (index, operator) in task.operators.iter().enumerate() {
            for effect in &operator.effects {
                if task.is_derived_variable(effect.variable) {
                    continue;
                }
                let pre = effect.pre.or_else(|| {
                    operator
                        .prevail
                        .iter()
                        .find(|fact| fact.variable == effect.variable)
                        .map(|fact| fact.value)
                });
                if pre == Some(effect.post) {
                    continue;
                }
                if let Some(value) = pre {
                    consumes[index].push((offsets[effect.variable] + value) as u32);
                }
                let written = &mut producers[offsets[effect.variable] + effect.post];
                if written.last() != Some(&(index as u32)) {
                    written.push(index as u32);
                }
            }
            consumes[index].sort_unstable();
            consumes[index].dedup();
        }
        let mut slack = vec![0i32; num_facts];
        for &fact in &initial {
            slack[fact] += 1;
        }
        for goal in &task.goals {
            if !task.is_derived_variable(goal.variable) {
                slack[offsets[goal.variable] + goal.value] -= 1;
            }
        }
        let scratch = relaxation.in_range(&workspace).then(|| Scratch {
            workspace,
            extra: Vec::new(),
            decreases: Vec::new(),
            members: Vec::new(),
            ends: Vec::new(),
            need: vec![0; num_facts],
            demanded: vec![false; num_facts],
            touched: Vec::new(),
            residual: costs[..num_operators].to_vec(),
            lowered: Vec::new(),
        });
        let lmcut = FdrLmCut {
            relaxation,
            offsets,
            initial,
            num_operators,
            scratch: std::cell::RefCell::new(scratch),
            free_effects: std::env::var("POTOROO_LMCUTR_EFFECTS").is_ok_and(|v| v == "1"),
            tokens: std::env::var("POTOROO_LMCUTR_TOKENS").map_or(true, |v| v != "0"),
            consumes,
            producers,
            slack,
            costs: costs[..num_operators].to_vec(),
            fd,
            evaluations: std::cell::RefCell::new(EvaluationCache::default()),
        };
        // Diagnostic (`POTOROO_ROOT_H=1`): the value at the root plan, whose
        // open conditions are the task's goals.
        if std::env::var("POTOROO_ROOT_H").is_ok_and(|v| v == "1") {
            let value =
                lmcut.evaluate_plan(std::iter::empty::<usize>(), task.goals.iter().copied());
            eprintln!(
                "root-h lmcutr={}",
                value.map_or("inf".to_string(), |v| v.to_string())
            );
        }
        Ok(lmcut)
    }

    /// LM-cut for a partial plan whose committed steps use `committed`
    /// (operator indices) and whose open conditions are `goals`: a lower
    /// bound on the cost of the steps any completion adds.
    ///
    /// The committed operators cost nothing in the relaxed task. A
    /// linearised completion, deletes ignored, is then a relaxed plan from
    /// the initial state that reaches every open condition, and it costs
    /// what its new steps cost; so LM-cut, which is at most h+, is a lower
    /// bound. Unlike making the steps' effects initially true, a step's
    /// effects are reached only once its own conditions are, so steps cannot
    /// support one another in a cycle. `None`: an open condition is
    /// relaxed-unreachable, so the plan has no completion.
    pub(crate) fn evaluate_plan(
        &self,
        committed: impl IntoIterator<Item = usize, IntoIter: Clone>,
        goals: impl IntoIterator<Item = Fact, IntoIter: Clone>,
    ) -> Option<u32> {
        let committed = committed.into_iter();
        let goals = goals.into_iter();
        let mut cache = self.evaluations.borrow_mut();
        cache.probe.clear();
        // Operator IDs cannot equal this separator; every ID belongs to the
        // task's operator array. Goal IDs are already encoded finite-domain facts.
        let key = committed
            .clone()
            .chain([usize::MAX])
            .chain(goals.clone().map(|fact| self.encode(fact)));
        for item in key {
            if !cache.push(item) {
                return self.evaluate_plan_with(committed, goals, self.tokens);
            }
        }
        if let Some(value) = cache.get() {
            return value;
        }
        let value = self.evaluate_plan_with(committed, goals, self.tokens);
        cache.insert(value);
        value
    }

    /// [`Self::evaluate_plan`] with the token landmarks switched on or off.
    pub(crate) fn evaluate_plan_with(
        &self,
        committed: impl IntoIterator<Item = usize, IntoIter: Clone>,
        goals: impl IntoIterator<Item = Fact>,
        tokens: bool,
    ) -> Option<u32> {
        let committed = committed.into_iter();
        let mut scratch = self.scratch.borrow_mut();
        let Some(Scratch {
            workspace,
            extra,
            decreases,
            members,
            ends,
            need,
            demanded,
            touched,
            residual,
            lowered,
        }) = scratch.as_mut()
        else {
            let effects = committed
                .flat_map(|operator| self.relaxation.actions[operator].effects.iter().copied());
            let mut initial = self.initial.clone();
            initial.extend(effects);
            let goals: Vec<usize> = goals.into_iter().map(|fact| self.encode(fact)).collect();
            return self.relaxation.evaluate(&initial, &goals);
        };
        extra.clear();
        decreases.clear();
        touched.clear();
        for operator in committed.clone() {
            debug_assert!(operator < self.num_operators);
            if self.free_effects {
                extra.extend_from_slice(&self.relaxation.actions[operator].effects);
            } else {
                decreases.push((operator, 0));
            }
            if tokens {
                for &fact in &self.consumes[operator] {
                    if !demanded[fact as usize] {
                        demanded[fact as usize] = true;
                        touched.push(fact);
                        need[fact as usize] = -self.slack[fact as usize];
                    }
                    need[fact as usize] += 1;
                }
            }
        }
        members.clear();
        ends.clear();
        for fact in goals {
            members.push(self.encode(fact));
            ends.push(members.len());
        }
        let plain = self.run(workspace, extra, decreases, members, ends);
        if touched.is_empty() {
            return plain.map(|value| u32::try_from(value).unwrap_or(u32::MAX));
        }
        for operator in committed {
            for &fact in &self.relaxation.actions[operator].effects {
                if demanded[fact] {
                    need[fact] -= 1;
                }
            }
        }
        // Price the landmarks: each takes the cheapest producer's remaining
        // cost from every producer, a feasible dual of the landmark LP.
        let mut landmarks = 0u64;
        let mut dead = false;
        lowered.clear();
        for &fact in touched.iter() {
            let fact = fact as usize;
            demanded[fact] = false;
            if need[fact] <= 0 || dead {
                continue;
            }
            let writers = &self.producers[fact];
            let Some(weight) = writers.iter().map(|&o| residual[o as usize]).min() else {
                dead = true;
                continue;
            };
            if weight == 0 {
                continue;
            }
            landmarks += need[fact] as u64 * u64::from(weight);
            for &o in writers {
                if residual[o as usize] == self.costs[o as usize] {
                    lowered.push(o);
                }
                residual[o as usize] -= weight;
            }
        }
        let mut result = None;
        if !dead {
            if let Some(plain) = plain {
                result = Some(plain);
                if landmarks > 0 {
                    // The token decreases come first: a committed operator
                    // is then lowered again, to zero.
                    let zeroed = decreases.len();
                    decreases.extend(lowered.iter().map(|&o| (o as usize, residual[o as usize])));
                    decreases.rotate_left(zeroed);
                    result = self
                        .run(workspace, extra, decreases, members, ends)
                        .map(|rest| plain.max(landmarks + rest));
                }
            }
        }
        for &o in lowered.iter() {
            residual[o as usize] = self.costs[o as usize];
        }
        result.map(|value| u32::try_from(value).unwrap_or(u32::MAX))
    }

    /// One LM-cut run of [`Self::evaluate_plan`]: the incremental routine,
    /// or Fast Downward's tie-breaking under `POTOROO_LMCUT_FD=1`.
    fn run(
        &self,
        workspace: &mut Workspace,
        extra: &[usize],
        decreases: &[(usize, u32)],
        members: &[usize],
        ends: &[usize],
    ) -> Option<u64> {
        match &self.fd {
            Some(fd) => fd.evaluate_value(extra, decreases, members, ends),
            None => self
                .relaxation
                .evaluate_in(workspace, extra, decreases, members, ends)
                .map(|result| result.value),
        }
    }

    /// LM-cut from the state `values` (one value per variable; tasks with
    /// axioms are not supported) to the task's `goals`, with the operators in
    /// `free` at cost 0: the per-state heuristic of the free-task lookahead
    /// (`fdr_pocl::lookahead`). `None`: a goal is relaxed-unreachable.
    pub(crate) fn evaluate_state(
        &self,
        values: &[usize],
        free: &[usize],
        goals: &[Fact],
    ) -> Option<u32> {
        let initial: Vec<usize> = values
            .iter()
            .enumerate()
            .filter(|&(variable, _)| variable < self.offsets.len())
            .map(|(variable, &value)| self.offsets[variable] + value)
            .collect();
        let mut costs: Vec<u32> = self
            .relaxation
            .actions
            .iter()
            .map(|action| action.cost)
            .collect();
        for &operator in free {
            costs[operator] = 0;
        }
        let mut workspace = self.relaxation.workspace(&initial, &costs);
        let members: Vec<usize> = goals.iter().map(|&fact| self.encode(fact)).collect();
        let ends: Vec<usize> = (1..=members.len()).collect();
        self.relaxation
            .evaluate_in(&mut workspace, &[], &[], &members, &ends)
            .map(|result| u32::try_from(result.value).unwrap_or(u32::MAX))
    }

    /// LM-cut from the task's initial state plus `reusable`, to `goals`.
    pub(crate) fn evaluate(
        &self,
        reusable: impl IntoIterator<Item = Fact>,
        goals: impl IntoIterator<Item = Fact>,
    ) -> Option<u32> {
        let mut initial = self.initial.clone();
        initial.extend(reusable.into_iter().map(|fact| self.encode(fact)));
        let goals = goals
            .into_iter()
            .map(|fact| self.encode(fact))
            .collect::<Vec<_>>();
        self.relaxation.evaluate(&initial, &goals)
    }

    fn encode(&self, fact: Fact) -> usize {
        self.offsets[fact.variable] + fact.value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn action(preconditions: &[usize], effects: &[usize]) -> RelaxedAction {
        RelaxedAction::new(preconditions.to_vec(), effects.to_vec(), 1)
    }

    #[test]
    fn satisfied_and_unreachable_goals() {
        let task = RelaxedTask::new(1, vec![]).unwrap();
        assert_eq!(task.evaluate(&[0], &[0]), Some(0));
        assert_eq!(task.evaluate(&[], &[0]), None);
        assert_eq!(task.evaluate(&[], &[]), Some(0));
    }

    #[test]
    fn serial_chain_costs_every_action() {
        let task = RelaxedTask::new(
            3,
            vec![action(&[], &[0]), action(&[0], &[1]), action(&[1], &[2])],
        )
        .unwrap();
        assert_eq!(task.evaluate(&[], &[2]), Some(3));
    }

    #[test]
    fn joint_cut_is_stronger_than_hmax_on_a_fork() {
        // make-p is shared, but reaching q and r still needs both branch actions:
        // h_max is 2 while LM-cut is 3.
        let task = RelaxedTask::new(
            3,
            vec![action(&[], &[0]), action(&[0], &[1]), action(&[0], &[2])],
        )
        .unwrap();
        assert_eq!(task.evaluate(&[], &[1, 2]), Some(3));
    }

    #[test]
    fn one_multi_effect_action_is_charged_once() {
        let task = RelaxedTask::new(2, vec![action(&[], &[0, 1])]).unwrap();
        assert_eq!(task.evaluate(&[], &[0, 1]), Some(1));
    }

    #[test]
    fn zero_cost_actions_extend_the_goal_plateau() {
        let task = RelaxedTask::new(
            2,
            vec![action(&[], &[0]), RelaxedAction::new(vec![0], vec![1], 0)],
        )
        .unwrap();
        assert_eq!(task.evaluate(&[], &[1]), Some(1));
    }
    fn switch_task(
        values: &[&str],
        initial: usize,
        goal: Option<usize>,
        moves: &[(usize, usize)],
    ) -> Task {
        use crate::fdr::{Effect, Operator, Variable};
        Task {
            variables: vec![Variable {
                name: "v".into(),
                values: values.iter().map(|value| value.to_string()).collect(),
            }],
            mutex_groups: vec![],
            initial: vec![initial],
            goals: goal.map(|value| Fact::new(0, value)).into_iter().collect(),
            operators: moves
                .iter()
                .map(|&(pre, post)| Operator {
                    name: format!("{pre}-{post}"),
                    prevail: vec![],
                    effects: vec![Effect {
                        conditions: vec![],
                        variable: 0,
                        pre: Some(pre),
                        post,
                    }],
                    cost: 1,
                })
                .collect(),
            axioms: vec![],
        }
    }

    #[test]
    fn committed_steps_cannot_support_each_other_in_a_cycle() {
        // From a, b is one move away; b->c and c->b are committed, each
        // open on its own condition. Their effects are not free: one of them
        // must first be made applicable, which costs the move a->b.
        let task = switch_task(&["a", "b", "c"], 0, None, &[(0, 1), (1, 2), (2, 1)]);
        let lmcut = FdrLmCut::new(&task, ActionCost::Task).unwrap();
        let opens = [Fact::new(0, 1), Fact::new(0, 2)];
        assert_eq!(lmcut.evaluate_plan([1, 2], opens), Some(1));
        assert_eq!(lmcut.evaluate_plan([], opens), Some(2));
    }

    #[test]
    fn each_committed_consumer_needs_its_own_production() {
        // `use` turns the value off and `restore` turns it back on. Two
        // committed uses and the goal need three productions of "on"; the
        // initial state gives one, and delete relaxation sees no shortfall.
        let task = switch_task(&["off", "on"], 1, Some(1), &[(1, 0), (0, 1)]);
        let lmcut = FdrLmCut::new(&task, ActionCost::Task).unwrap();
        let on = Fact::new(0, 1);
        assert_eq!(lmcut.evaluate_plan([], [on]), Some(0));
        assert_eq!(lmcut.evaluate_plan([0, 0], [on, on, on]), Some(2));
        // A committed restore supplies one of them.
        assert_eq!(
            lmcut.evaluate_plan([0, 0, 1], [on, on, on, Fact::new(0, 0)]),
            Some(1)
        );
    }
    #[test]
    fn cached_plan_values_match_uncached_with_tokens_free_effects_and_dead_ends() {
        let mut task = switch_task(
            &["off", "on", "other", "unreachable"],
            1,
            Some(1),
            &[(1, 0), (0, 1), (1, 2), (2, 0)],
        );
        task.operators[2].cost = 3;
        task.operators[3].cost = 0;
        for tokens in [false, true] {
            for free_effects in [false, true] {
                let mut lmcut = FdrLmCut::new(&task, ActionCost::Task).unwrap();
                lmcut.tokens = tokens;
                lmcut.free_effects = free_effects;
                // Retain order and multiplicity in both halves of the key.
                let committed = [
                    vec![],
                    vec![0],
                    vec![0, 0],
                    vec![0, 1],
                    vec![1, 0],
                    vec![2, 3],
                ];
                let goals = [
                    vec![],
                    vec![0],
                    vec![1],
                    vec![3],
                    vec![0, 1],
                    vec![1, 0],
                    vec![1, 1],
                ];
                for steps in &committed {
                    for values in &goals {
                        let goals: Vec<_> = values.iter().map(|&v| Fact::new(0, v)).collect();
                        let expected = lmcut.evaluate_plan_with(
                            steps.iter().copied(),
                            goals.iter().copied(),
                            tokens,
                        );
                        assert_eq!(
                            lmcut.evaluate_plan(steps.iter().copied(), goals.iter().copied()),
                            expected
                        );
                        let (actual, allocations) = crate::alloc_test::allocations_during(|| {
                            lmcut.evaluate_plan(steps.iter().copied(), goals.iter().copied())
                        });
                        assert_eq!(actual, expected);
                        assert_eq!(allocations, 0, "a repeated query should not allocate");
                    }
                }
                assert_eq!(
                    lmcut.evaluations.borrow().entries.len(),
                    committed.len() * goals.len()
                );
                assert_eq!(lmcut.evaluate_plan([], [Fact::new(0, 3)]), None);
            }
        }
    }

    #[test]
    fn evaluation_cache_bounds_retained_keys_and_preserves_recent_dead_ends() {
        let mut cache = EvaluationCache::default();
        cache.probe.push(0);
        cache.insert(None);
        for key in 1..=EvaluationCache::MAX_ENTRIES * 2 {
            cache.probe.clear();
            cache.probe.push(0);
            assert_eq!(cache.get(), Some(None));
            cache.probe[0] = key;
            assert_eq!(cache.get(), None);
            cache.insert(Some(key as u32));
            assert!(cache.entries.len() <= EvaluationCache::MAX_ENTRIES);
        }
        cache.probe[0] = 1;
        assert_eq!(cache.get(), None, "old entries are evicted");
        cache.probe.clear();
        for value in 0..EvaluationCache::MAX_ELEMENTS {
            assert!(cache.push(value));
        }
        assert!(!cache.push(0));
        cache.insert(Some(7));
        assert_eq!(cache.get(), Some(Some(7)));
        assert_eq!(cache.entries.len(), 1);
        assert_eq!(cache.elements, EvaluationCache::MAX_ELEMENTS);
        assert!(cache.probe.capacity() <= EvaluationCache::MAX_ELEMENTS);
    }

    #[test]
    fn oversized_plan_queries_bypass_the_cache_without_losing_existing_entries() {
        let task = switch_task(&["off", "on"], 0, Some(1), &[(0, 1)]);
        let lmcut = FdrLmCut::new(&task, ActionCost::Task).unwrap();
        let on = Fact::new(0, 1);
        assert_eq!(lmcut.evaluate_plan([], [on]), Some(1));
        let many = std::iter::repeat_n(on, EvaluationCache::MAX_ELEMENTS);
        assert_eq!(lmcut.evaluate_plan([], many), Some(1));
        assert_eq!(lmcut.evaluations.borrow().entries.len(), 1);
        assert!(lmcut.evaluations.borrow().probe.capacity() <= EvaluationCache::MAX_ELEMENTS);
        assert_eq!(lmcut.evaluate_plan([], [on]), Some(1));
    }
}
