//! Native landmark-cut evaluation over a delete-relaxed finite-domain task.
//!
//! Facts are propositionized finite-domain equalities. Different values of one
//! SAS+ variable may therefore coexist in the relaxed fact set, as usual for
//! delete-relaxation heuristics. The evaluator accepts node-specific initial
//! facts and goals so one preprocessed operator graph can serve every POCL node.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use thiserror::Error;

const UNREACHED: u32 = u32::MAX;

/// `POTOROO_LFDR_LMCUT_FD=2` (off by default): Fast Downward's zero-cost
/// tie-breaking in the incremental routine, as `POTOROO_LMCUT_FD=2` in
/// [`crate::lmcut_fdr`]. `=1` is the exact port ([`crate::lmcut_fd`]).
fn fd_rules() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var("POTOROO_LFDR_LMCUT_FD").is_ok_and(|v| v == "2"))
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub(crate) enum BuildError {
    #[error("LM-cut action references fact {fact}, but the task has only {num_facts} facts")]
    InvalidFact { fact: usize, num_facts: usize },
}

#[derive(Debug, Clone)]
pub(crate) struct RelaxedAction {
    preconditions: Vec<usize>,
    effects: Vec<usize>,
    /// The stored cost, read only by the tests' from-scratch evaluation;
    /// the incremental routine takes its costs from the caller.
    #[cfg(test)]
    cost: u32,
}

impl RelaxedAction {
    pub(crate) fn new(preconditions: Vec<usize>, effects: Vec<usize>, cost: u32) -> Self {
        #[cfg(not(test))]
        let _ = cost;
        RelaxedAction {
            preconditions,
            effects,
            #[cfg(test)]
            cost,
        }
    }
}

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
    in_cut: Vec<u32>,
    round: u32,
    /// Overwritten values, newest last.
    fact_log: Vec<(u32, u32)>,
    supporter_log: Vec<(u32, u32, u32)>,
    cost_log: Vec<(u32, u32)>,
    plateau: Vec<usize>,
    queue: Vec<usize>,
    /// `cost << 32 | fact`, lowest first: the order of `(cost, fact)` pairs
    /// in one word.
    heap: BinaryHeap<Reverse<u64>>,
}

impl Workspace {
    /// The h^max cost of `fact` from the base initial state (`u32::MAX`: unreached).
    #[cfg(test)]
    pub(crate) fn fact_cost(&self, fact: usize) -> u32 {
        self.fact_costs[fact]
    }

    /// Lowers a fact's cost and queues it for propagation.
    fn lower(&mut self, fact: usize, cost: u32) {
        if cost < self.fact_costs[fact] {
            self.fact_log.push((fact as u32, self.fact_costs[fact]));
            self.fact_costs[fact] = cost;
            debug_assert!(fact <= u32::MAX as usize);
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
            self.supporters[action as usize] = supporter;
            self.supporter_costs[action as usize] = cost;
        }
        while let Some((action, cost)) = self.cost_log.pop() {
            self.residual[action as usize] = cost;
        }
        self.heap.clear();
    }
}

/// A preprocessed relaxed operator graph. Initial facts and goals are supplied
/// to [`evaluate_in`](Self::evaluate_in), allowing a single graph to serve all nodes.
#[derive(Debug, Clone)]
pub(crate) struct RelaxedTask {
    num_facts: usize,
    actions: Vec<RelaxedAction>,
    precondition_of: Vec<Vec<usize>>,
    effect_of: Vec<Vec<usize>>,
    no_preconditions: Vec<usize>,
}

impl RelaxedTask {
    /// Preconditions and effects of an action.
    pub(crate) fn action(&self, action: usize) -> (&[usize], &[usize]) {
        let a = &self.actions[action];
        (&a.preconditions, &a.effects)
    }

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

        Ok(RelaxedTask {
            num_facts,
            actions,
            precondition_of,
            effect_of,
            no_preconditions,
        })
    }

    /// Evaluates LM-cut. `None` denotes a relaxed-unreachable goal.
    #[cfg(test)]
    pub(crate) fn evaluate(&self, initial: &[usize], goals: &[usize]) -> Option<u32> {
        self.evaluate_from_scratch(initial, goals)
    }

    /// LM-cut recomputing h_max from scratch for every cut, under the stored
    /// costs: the reference the tests check the incremental scheme of
    /// [`RelaxedTask::evaluate_in`] against (which may break supporter ties
    /// differently).
    #[cfg(test)]
    fn evaluate_from_scratch(&self, initial: &[usize], goals: &[usize]) -> Option<u32> {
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
                let cost = hmax.fact_costs[goal];
                if cost == UNREACHED {
                    return None;
                }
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

    pub(crate) fn num_actions(&self) -> usize {
        self.actions.len()
    }

    pub(crate) fn num_facts(&self) -> usize {
        self.num_facts
    }

    /// The actions with `fact` among their effects.
    pub(crate) fn achievers(&self, fact: usize) -> &[usize] {
        &self.effect_of[fact]
    }

    pub(crate) fn preconditions(&self, action: usize) -> &[usize] {
        &self.actions[action].preconditions
    }

    pub(crate) fn effects(&self, action: usize) -> &[usize] {
        &self.actions[action].effects
    }

    /// LM-cut with `costs[action]` in place of the stored costs, returning
    /// the cuts. Each goal is a disjunction of facts, as if a zero-cost unit
    /// action led from each member to an artificial goal fact; every goal
    /// must be reached. `None` denotes a relaxed-unreachable goal.
    ///
    /// The cuts' weights are a cost partition: they sum to the value, and
    /// the weights of the cuts containing an action sum to at most its cost.
    /// A cut holds only actions of positive residual cost whose selected
    /// supporter lies outside the goal zone, so every relaxed plan uses one
    /// of them whatever the costs.
    #[cfg(test)]
    pub(crate) fn evaluate_costed(
        &self,
        initial: &[usize],
        goals: &[Vec<usize>],
        costs: &[u32],
    ) -> Option<CutResult> {
        assert_eq!(costs.len(), self.actions.len());
        if initial.iter().any(|&fact| fact >= self.num_facts) {
            return goals.is_empty().then(|| CutResult {
                value: 0,
                cuts: Vec::new(),
            });
        }
        let members: Vec<usize> = goals.iter().flatten().copied().collect();
        let mut ends = Vec::with_capacity(goals.len());
        let mut end = 0;
        for goal in goals {
            end += goal.len();
            ends.push(end);
        }
        let mut workspace = self.workspace(initial, costs);
        self.evaluate_in(&mut workspace, &[], &[], &members, &ends)
    }

    /// h_max and its supporters from `initial` under `costs`: the state
    /// every [`RelaxedTask::evaluate_in`] call starts from and restores.
    pub(crate) fn workspace(&self, initial: &[usize], costs: &[u32]) -> Workspace {
        assert_eq!(costs.len(), self.actions.len());
        let hmax = self.hmax(initial, costs);
        let supporter_costs = hmax
            .supporters
            .iter()
            .map(|supporter| supporter.map_or(0, |fact| hmax.fact_costs[fact]))
            .collect();
        Workspace {
            initial: initial.to_vec(),
            supporters: hmax
                .supporters
                .iter()
                .map(|supporter| supporter.map_or(NO_SUPPORTER, |fact| fact as u32))
                .collect(),
            supporter_costs,
            fact_costs: hmax.fact_costs,
            reached: hmax.reached,
            residual: costs.to_vec(),
            goal_zone: vec![0; self.num_facts],
            before: vec![0; self.num_facts + 1],
            in_cut: vec![0; self.actions.len()],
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
                for &effect in &self.actions[action_id].effects {
                    ws.lower(effect, target);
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
        while let Some(Reverse(entry)) = ws.heap.pop() {
            let (popped_cost, fact) =
                ((entry >> 32) as u32, (entry & u64::from(u32::MAX)) as usize);
            if popped_cost != ws.fact_costs[fact] {
                continue;
            }
            for &action_id in &self.precondition_of[fact] {
                if ws.supporters[action_id] != fact as u32
                    || ws.supporter_costs[action_id] <= popped_cost
                {
                    continue;
                }
                let (supporter, supporter_cost) = self.actions[action_id]
                    .preconditions
                    .iter()
                    .map(|&precondition| (precondition, ws.fact_costs[precondition]))
                    .max_by_key(|&(_, cost)| cost)
                    .expect("an action with a supporter has preconditions");
                ws.supporter_log.push((
                    action_id as u32,
                    ws.supporters[action_id],
                    ws.supporter_costs[action_id],
                ));
                ws.supporters[action_id] = supporter as u32;
                if supporter_cost == ws.supporter_costs[action_id] {
                    continue;
                }
                ws.supporter_costs[action_id] = supporter_cost;
                let target = supporter_cost.saturating_add(ws.residual[action_id]);
                for &effect in &self.actions[action_id].effects {
                    ws.lower(effect, target);
                }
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
                ws.in_cut.fill(0);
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
                if index == 0 || cost > goal_cost {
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
                // zero-cost achiever; otherwise keep the choice above.
                let mut best: Option<usize> = None;
                let mut begin = 0;
                for &end in ends {
                    if end == begin + 1 {
                        let fact = members[begin];
                        if ws.fact_costs[fact] == goal_cost
                            && best.is_none_or(|b| fact < members[b])
                            && self.effect_of[fact].iter().all(|&a| ws.residual[a] != 0)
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
                for &action_id in &self.effect_of[fact] {
                    if ws.residual[action_id] != 0 || !ws.reached[action_id] {
                        continue;
                    }
                    if fd_rules() && ws.supporters[action_id] != NO_SUPPORTER {
                        // FD's break_supporter_ties, logged for restore.
                        let target = ws.supporter_costs[action_id];
                        let chosen =
                            self.actions[action_id]
                                .preconditions
                                .iter()
                                .copied()
                                .find(|&pre| {
                                    ws.fact_costs[pre] == target
                                        && (ws.goal_zone[pre] == round
                                            || self.effect_of[pre]
                                                .iter()
                                                .all(|&a| ws.residual[a] != 0))
                                });
                        if let Some(pre) = chosen {
                            if pre as u32 != ws.supporters[action_id] {
                                ws.supporter_log.push((
                                    action_id as u32,
                                    ws.supporters[action_id],
                                    target,
                                ));
                                ws.supporters[action_id] = pre as u32;
                            }
                        }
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
            ws.queue.clear();
            ws.before[start] = round;
            ws.queue.push(start);
            for index in 0..ws.initial.len() + extra_initial.len() {
                let fact = match ws.initial.get(index) {
                    Some(&fact) => fact,
                    None => extra_initial[index - ws.initial.len()],
                };
                if ws.goal_zone[fact] != round && ws.before[fact] != round {
                    ws.before[fact] = round;
                    ws.queue.push(fact);
                }
            }

            let mut cut = Vec::new();
            while let Some(node) = ws.queue.pop() {
                let action_ids: &[usize] = if node == start {
                    &self.no_preconditions
                } else {
                    &self.precondition_of[node]
                };
                for &action_id in action_ids {
                    let selected = if ws.supporters[action_id] == NO_SUPPORTER {
                        node == start && ws.reached[action_id]
                    } else {
                        ws.supporters[action_id] as usize == node
                    };
                    if !selected {
                        continue;
                    }
                    if self.actions[action_id]
                        .effects
                        .iter()
                        .any(|&effect| ws.goal_zone[effect] == round)
                    {
                        if ws.residual[action_id] > 0 && ws.in_cut[action_id] != round {
                            ws.in_cut[action_id] = round;
                            cut.push(action_id);
                        }
                        continue;
                    }
                    for &effect in &self.actions[action_id].effects {
                        if ws.before[effect] != round {
                            ws.before[effect] = round;
                            ws.queue.push(effect);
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
                for &effect in &self.actions[action_id].effects {
                    ws.lower(effect, target);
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
        let mut fact_costs = vec![UNREACHED; self.num_facts];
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
             fact_costs: &mut [u32],
             queue: &mut BinaryHeap<(Reverse<u32>, Reverse<usize>)>| {
                if cost < fact_costs[fact] {
                    fact_costs[fact] = cost;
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
            if popped_cost != fact_costs[fact] {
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
    fact_costs: Vec<u32>,
    supporters: Vec<Option<usize>>,
    reached: Vec<bool>,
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

    fn singles(goals: &[usize]) -> Vec<Vec<usize>> {
        goals.iter().map(|&g| vec![g]).collect()
    }

    #[test]
    fn costed_matches_evaluate_on_stored_costs() {
        let task = RelaxedTask::new(
            3,
            vec![action(&[], &[0]), action(&[0], &[1]), action(&[0], &[2])],
        )
        .unwrap();
        let result = task
            .evaluate_costed(&[], &singles(&[1, 2]), &[1, 1, 1])
            .unwrap();
        assert_eq!(Some(result.value as u32), task.evaluate(&[], &[1, 2]));
    }

    #[test]
    fn cuts_sum_to_value_and_respect_costs() {
        let task = RelaxedTask::new(
            4,
            vec![
                action(&[], &[0]),
                action(&[0], &[1]),
                action(&[0], &[2]),
                action(&[1, 2], &[3]),
            ],
        )
        .unwrap();
        let costs = [60, 30, 45, 10];
        let result = task.evaluate_costed(&[], &singles(&[3]), &costs).unwrap();
        assert_eq!(
            result.cuts.iter().map(|c| c.weight as u64).sum::<u64>(),
            result.value
        );
        assert!(result.value > 0);
        for (a, &cost) in costs.iter().enumerate() {
            let used: u32 = result
                .cuts
                .iter()
                .filter(|c| c.operators.contains(&a))
                .map(|c| c.weight)
                .sum();
            assert!(used <= cost);
        }
    }

    #[test]
    fn zero_cost_actions_terminate() {
        let task = RelaxedTask::new(
            3,
            vec![action(&[], &[0]), action(&[0], &[1]), action(&[1], &[2])],
        )
        .unwrap();
        let result = task
            .evaluate_costed(&[], &singles(&[2]), &[0, 0, 0])
            .unwrap();
        assert_eq!(result.value, 0);
        assert!(result.cuts.is_empty());
    }

    #[test]
    fn reduced_costs_lower_the_value() {
        let task = RelaxedTask::new(2, vec![action(&[], &[0]), action(&[0], &[1])]).unwrap();
        assert_eq!(
            task.evaluate_costed(&[], &singles(&[1]), &[60, 60])
                .unwrap()
                .value,
            120
        );
        assert_eq!(
            task.evaluate_costed(&[], &singles(&[1]), &[0, 60])
                .unwrap()
                .value,
            60
        );
    }

    #[test]
    fn disjunctive_goal_takes_the_cheaper_member() {
        // Fact 1 needs two actions, fact 2 one; the goal is either.
        let task = RelaxedTask::new(
            3,
            vec![action(&[], &[0]), action(&[0], &[1]), action(&[], &[2])],
        )
        .unwrap();
        let goal = vec![vec![1, 2]];
        assert_eq!(
            task.evaluate_costed(&[], &goal, &[1, 1, 1]).unwrap().value,
            1
        );
        // An empty disjunction cannot be reached.
        assert!(task.evaluate_costed(&[], &[vec![]], &[1, 1, 1]).is_none());
        // Both members unreachable.
        let dead = RelaxedTask::new(2, vec![]).unwrap();
        assert!(dead.evaluate_costed(&[], &[vec![0, 1]], &[]).is_none());
    }

    #[test]
    fn disjunctive_goals_are_conjoined() {
        // Two disjunctive goals with disjoint single-action members: both pay.
        let task = RelaxedTask::new(
            4,
            vec![
                action(&[], &[0]),
                action(&[], &[1]),
                action(&[], &[2]),
                action(&[], &[3]),
            ],
        )
        .unwrap();
        let goals = vec![vec![0, 1], vec![2, 3]];
        assert_eq!(
            task.evaluate_costed(&[], &goals, &[1, 1, 1, 1])
                .unwrap()
                .value,
            2
        );
    }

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

    /// LM-cut on random small tasks: never above the exact relaxed cost,
    /// never below h_max, dead exactly when the relaxed task is unsolvable,
    /// and its cuts are a cost partition.
    #[test]
    fn random_tasks_stay_between_hmax_and_h_plus() {
        let mut seed = 0x2545F4914F6CDD1Du64;
        let mut rand = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        let mut positive = 0;
        let mut strict = 0;
        for _ in 0..3000 {
            let num_facts = 3 + rand(8);
            let num_actions = 1 + rand(12);
            let mut spec = Vec::new();
            let mut costs = Vec::new();
            for _ in 0..num_actions {
                let pre: Vec<usize> = (0..rand(3)).map(|_| rand(num_facts)).collect();
                let eff: Vec<usize> = (0..1 + rand(2)).map(|_| rand(num_facts)).collect();
                spec.push((pre, eff));
                costs.push([0, 1, 1, 2, 3, 60][rand(6)]);
            }
            let initial: Vec<usize> = (0..rand(3)).map(|_| rand(num_facts)).collect();
            let goals: Vec<Vec<usize>> = (0..1 + rand(3))
                .map(|_| (0..1 + rand(2)).map(|_| rand(num_facts)).collect())
                .collect();
            let task = RelaxedTask::new(
                num_facts,
                spec.iter()
                    .map(|(p, e)| RelaxedAction::new(p.clone(), e.clone(), 1))
                    .collect(),
            )
            .unwrap();
            let exact = h_plus(num_facts, &spec, &costs, &initial, &goals);
            let result = task.evaluate_costed(&initial, &goals, &costs);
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
                "LM-cut {} > h+ {exact}: {spec:?} {costs:?} {initial:?} {goals:?}",
                result.value
            );
            let hmax = task.hmax(&initial, &costs);
            let goal_hmax = goals
                .iter()
                .map(|g| g.iter().map(|&f| hmax.fact_costs[f]).min().unwrap())
                .max()
                .unwrap();
            assert!(result.value >= u64::from(goal_hmax));
            assert_eq!(
                result.cuts.iter().map(|c| u64::from(c.weight)).sum::<u64>(),
                result.value
            );
            for (a, &cost) in costs.iter().enumerate() {
                let used: u32 = result
                    .cuts
                    .iter()
                    .filter(|c| c.operators.contains(&a))
                    .map(|c| c.weight)
                    .sum();
                assert!(used <= cost);
            }
            // Every cut is a landmark: without its actions the goal is unreachable.
            for cut in &result.cuts {
                let kept: Vec<(Vec<usize>, Vec<usize>)> = spec
                    .iter()
                    .enumerate()
                    .filter(|(a, _)| !cut.operators.contains(a))
                    .map(|(_, x)| x.clone())
                    .collect();
                let kept_costs: Vec<u32> = (0..spec.len())
                    .filter(|a| !cut.operators.contains(a))
                    .map(|a| costs[a])
                    .collect();
                assert!(
                    h_plus(num_facts, &kept, &kept_costs, &initial, &goals).is_none(),
                    "cut is not a landmark"
                );
            }
            // The same query from a shared workspace, with extra initial
            // facts and lowered costs: still below the exact cost of the
            // changed task, repeatable, and the base is restored after.
            let members: Vec<usize> = goals.iter().flatten().copied().collect();
            let ends: Vec<usize> = goals
                .iter()
                .scan(0, |end, g| {
                    *end += g.len();
                    Some(*end)
                })
                .collect();
            let mut workspace = task.workspace(&initial, &costs);
            let extra: Vec<usize> = (0..rand(3)).map(|_| rand(num_facts)).collect();
            let mut lowered = costs.clone();
            let mut decreases = Vec::new();
            for _ in 0..rand(4) {
                let action = rand(num_actions);
                lowered[action] /= 2;
                decreases.push((action, lowered[action]));
            }
            let more: Vec<usize> = initial.iter().chain(&extra).copied().collect();
            let exact_changed = h_plus(num_facts, &spec, &lowered, &more, &goals)
                .expect("more facts keep it solvable");
            let first = task
                .evaluate_in(&mut workspace, &extra, &decreases, &members, &ends)
                .expect("solvable");
            assert!(
                first.value <= exact_changed,
                "{} > {exact_changed}",
                first.value
            );
            let again = task
                .evaluate_in(&mut workspace, &extra, &decreases, &members, &ends)
                .expect("solvable");
            assert_eq!(first, again);
            let base = task
                .evaluate_in(&mut workspace, &[], &[], &members, &ends)
                .expect("solvable");
            assert_eq!(base, result);
            positive += usize::from(exact > 0);
            strict += usize::from(result.value > u64::from(goal_hmax));
        }
        assert!(positive > 500 && strict > 50, "{positive} {strict}");
    }

    /// The from-scratch `evaluate` recomputes h_max for every cut, as
    /// it always has; the incremental scheme may pick other supporters and
    /// reach a different (also valid) value. Here the exact relaxed cost is
    /// 5, from scratch finds 5 and the incremental scheme 4.
    #[test]
    fn ground_evaluate_keeps_its_from_scratch_values() {
        let spec: [(&[usize], &[usize]); 7] = [
            (&[3, 4], &[6]),
            (&[], &[6, 7]),
            (&[1], &[6, 2]),
            (&[3, 0], &[5, 1]),
            (&[7], &[3, 7]),
            (&[6, 6], &[0]),
            (&[], &[4, 3]),
        ];
        let task = RelaxedTask::new(8, spec.iter().map(|(p, e)| action(p, e)).collect()).unwrap();
        assert_eq!(task.evaluate(&[], &[6, 2]), Some(5));
        let incremental = task
            .evaluate_costed(&[], &singles(&[6, 2]), &[1; 7])
            .unwrap();
        assert_eq!(incremental.value, 4);
    }

    #[test]
    fn a_base_whose_costs_overflow_is_out_of_range() {
        let task = RelaxedTask::new(2, vec![action(&[], &[0]), action(&[0], &[1])]).unwrap();
        // 3e9 + 3e9 does not fit 32 bits: fact 1 would look unreachable.
        let overflowing = task.workspace(&[], &[3_000_000_000, 3_000_000_000]);
        assert!(!task.in_range(&overflowing));
        let fine = task.workspace(&[], &[1_000_000_000, 1_000_000_000]);
        assert!(task.in_range(&fine));
        // Many expensive actions that are not on one path are fine.
        let wide = RelaxedTask::new(1, (0..8).map(|_| action(&[], &[0])).collect()).unwrap();
        assert!(wide.in_range(&wide.workspace(&[], &[1_000_000_000; 8])));
    }
}
