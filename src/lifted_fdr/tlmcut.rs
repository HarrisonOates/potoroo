//! Admissible rankings for lifted FDR plans: `LMCUT` and `TLMCUT`.
//!
//! The cut component is LM-cut (Helmert & Domshlak, ICAPS 2009) on the
//! ground relaxed task ([`super::relaxed`]) with a node-specific initial
//! state and goal:
//!
//! * the initial facts are the task's, plus every ground fact a committed
//!   step's assignment may write under the plan's bindings;
//! * each open condition is a goal: the disjunction of the ground facts it
//!   admits under the bindings.
//!
//! Soundness (`docs/lifted-fdr-tlmcut.md`, L1): in a linearised solution of
//! the node, dropping the committed steps and ignoring deletes leaves a
//! relaxed plan from these initial facts that reaches every goal, and its
//! cost is that of the steps the solution adds. An open condition admitting
//! too many facts to enumerate is left out, which only lowers the value; one
//! admitting no reachable fact proves the node has no solution.

use crate::lmcut::CutResult;

use super::plan::{Ctx, Plan};
use super::relaxed::{BuildError, Relaxed, ADMIT_LIMIT, GROUND_LIMIT, SCALE};
use super::token::{Deficiency, Tokens};

/// The cut component: one ground relaxed task for every node.
pub struct Cuts {
    relaxed: Relaxed,
    admit_limit: usize,
    /// Committed steps are free actions rather than free effects
    /// (`POTOROO_LFDR_CAUSAL=1`; off by default: fewer expansions, slower
    /// evaluations, 117 against 120 solved at 10 s).
    causal: bool,
    /// Also add alternation landmarks ([`alternations`];
    /// `POTOROO_LFDR_ALT=1`, off by default).
    pub(crate) alt: bool,
    /// Also add coverage landmarks ([`Tokens::coverage`];
    /// `POTOROO_LFDR_COVER=1`, off by default).
    pub(crate) cover: bool,
    /// Net-change rows for `OCSEQ`, built on first use.
    net_change: std::cell::OnceCell<super::oclp::NetChange>,
    /// Also take the incremental net-change LP ([`super::oclp::SeqLp`];
    /// `POTOROO_LFDR_SEQ=1`, off by default).
    pub(crate) seq: bool,
    /// With `seq`, also add producer rows for committed steps' conditions
    /// (`POTOROO_LFDR_SEQ_COND=1`, off by default; [`super::oclp::SeqLp`]).
    pub(crate) seq_cond: bool,
    seq_lp: std::cell::OnceCell<super::oclp::SeqLp>,
    /// Also take the ground-core bound ([`Cuts::ground_core`];
    /// `POTOROO_LFDR_CORE=1`, off by default).
    core: bool,
    /// Scaled cost per schema.
    schema_costs: Vec<u32>,
    /// Fast Downward's LM-cut tie-breaking (`POTOROO_LFDR_LMCUT_FD=1`, off
    /// by default), in place of the incremental routine.
    fd: Option<crate::lmcut_fd::FdLmCut>,
    /// h_max from the task's initial state under the schema costs, which
    /// every evaluation starts from and restores, and reused buffers.
    scratch: std::cell::RefCell<Scratch>,
}

struct Scratch {
    workspace: crate::lmcut::Workspace,
    admit: super::relaxed::AdmitScratch,
    extra: Vec<usize>,
    members: Vec<usize>,
    ends: Vec<usize>,
    decreases: Vec<(usize, u32)>,
    /// Ground actions a committed step may be: free in the relaxation.
    zeroed: Vec<usize>,
    scratch_facts: Vec<usize>,
    fact_mark: Vec<u32>,
    cond_mark: Vec<u32>,
    action_mark: Vec<u32>,
    stamp: u32,
    kept: Vec<bool>,
    /// The ground effects of the kept steps, the scaled cost of the others,
    /// and each goal's consumer ([`Cuts::ground_core`]).
    core_extra: Vec<usize>,
    given_up: u64,
    goal_consumer: Vec<usize>,
    core_members: Vec<usize>,
    core_ends: Vec<usize>,
}

/// The whole-number value of a scaled bound. Plan costs are integers, so
/// rounding a lower bound up keeps it a lower bound.
pub fn unscale(total: u64) -> f32 {
    total.div_ceil(u64::from(SCALE)) as f32
}

impl Cuts {
    pub fn new(ctx: &Ctx) -> Result<Cuts, BuildError> {
        Self::with_admit_limit(ctx, ADMIT_LIMIT)
    }

    /// As [`Cuts::new`], enumerating at most `admit_limit` ground facts per
    /// open condition or committed assignment.
    pub fn with_admit_limit(ctx: &Ctx, admit_limit: usize) -> Result<Cuts, BuildError> {
        let relaxed = Relaxed::build(ctx, GROUND_LIMIT)?;
        let schema_costs = ctx
            .task
            .schemas
            .iter()
            .map(|schema| {
                u32::try_from(schema.cost)
                    .ok()
                    .and_then(|c| c.checked_mul(SCALE))
                    .ok_or(BuildError::CostRange)
            })
            .collect::<Result<_, _>>()?;
        let workspace = relaxed.task.workspace(&relaxed.initial, &relaxed.costs);
        // h_max adds action costs along a path in `u32`, with `u32::MAX`
        // meaning unreachable.
        if !relaxed.task.in_range(&workspace) {
            return Err(BuildError::CostSum);
        }
        let fd = std::env::var("POTOROO_LFDR_LMCUT_FD")
            .is_ok_and(|v| v == "1")
            .then(|| {
                let task = &relaxed.task;
                let actions: Vec<(Vec<usize>, Vec<usize>)> = (0..task.num_actions())
                    .map(|a| (task.preconditions(a).to_vec(), task.effects(a).to_vec()))
                    .collect();
                let mut initial = relaxed.initial.clone();
                initial.sort_unstable();
                initial.dedup();
                crate::lmcut_fd::FdLmCut::new(
                    task.num_facts(),
                    &actions,
                    &relaxed.costs,
                    &initial,
                    SCALE,
                )
            });
        Ok(Cuts {
            fd,
            relaxed,
            admit_limit,
            causal: std::env::var("POTOROO_LFDR_CAUSAL").is_ok_and(|v| v == "1"),
            core: std::env::var("POTOROO_LFDR_CORE").is_ok_and(|v| v == "1"),
            alt: std::env::var("POTOROO_LFDR_ALT").is_ok_and(|v| v == "1"),
            cover: std::env::var("POTOROO_LFDR_COVER").is_ok_and(|v| v == "1"),
            net_change: Default::default(),
            seq: std::env::var("POTOROO_LFDR_SEQ").is_ok_and(|v| v == "1"),
            seq_cond: std::env::var("POTOROO_LFDR_SEQ_COND").is_ok_and(|v| v == "1"),
            seq_lp: Default::default(),
            schema_costs,
            scratch: std::cell::RefCell::new(Scratch {
                workspace,
                admit: Default::default(),
                extra: Vec::new(),
                members: Vec::new(),
                ends: Vec::new(),
                decreases: Vec::new(),
                zeroed: Vec::new(),
                scratch_facts: Vec::new(),
                fact_mark: Vec::new(),
                cond_mark: Vec::new(),
                action_mark: Vec::new(),
                stamp: 0,
                kept: Vec::new(),
                core_extra: Vec::new(),
                given_up: 0,
                goal_consumer: Vec::new(),
                core_members: Vec::new(),
                core_ends: Vec::new(),
            }),
        })
    }

    /// Scaled cost per schema.
    pub fn schema_costs(&self) -> &[u32] {
        &self.schema_costs
    }

    pub fn relaxed(&self) -> &Relaxed {
        &self.relaxed
    }

    /// LM-cut for `plan` under the schema costs, or under `residual`
    /// (scaled, per schema, each at most the schema's cost). `None`: the
    /// plan has no solution.
    pub(crate) fn evaluate(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        residual: Option<&[u32]>,
    ) -> Option<CutResult> {
        if !self.prepare(ctx, plan) {
            return None;
        }
        self.run(residual)
    }

    /// Builds the node's relaxed task: the free facts and actions of the
    /// committed steps and the goals of the open conditions. Every later
    /// [`Cuts::run`] and [`Cuts::ground_core`] is for this plan. `false`:
    /// an open condition admits no reachable fact, so the plan is dead.
    pub(crate) fn prepare(&self, ctx: &Ctx, plan: &Plan) -> bool {
        let relaxed = &self.relaxed;
        let mut scratch = self.scratch.borrow_mut();
        let Scratch {
            admit,
            extra,
            members,
            ends,
            zeroed,
            scratch_facts,
            fact_mark,
            cond_mark,
            action_mark,
            stamp,
            kept,
            core_extra,
            given_up,
            goal_consumer,
            ..
        } = &mut *scratch;
        extra.clear();
        zeroed.clear();
        core_extra.clear();
        kept.clear();
        kept.resize(plan.num_steps() + 1, false);
        *given_up = 0;
        if fact_mark.len() != relaxed.task.num_facts() {
            fact_mark.clear();
            fact_mark.resize(relaxed.task.num_facts(), 0);
            cond_mark.clear();
            cond_mark.resize(relaxed.task.num_facts(), 0);
            action_mark.clear();
            action_mark.resize(relaxed.task.num_actions(), 0);
        }
        for step in 1..=plan.num_steps() {
            let schema = ctx.schema_of(plan, step);
            let first = extra.len();
            let mut bounded = true;
            // Every assignment admits at most one fact: the effects are
            // ground.
            let mut ground = true;
            for assign in &schema.assigns {
                let before = extra.len();
                if !relaxed.admitted_into(
                    ctx,
                    plan,
                    step,
                    &assign.fact,
                    self.admit_limit,
                    admit,
                    extra,
                ) {
                    bounded = false;
                    // Unconstrained: every reachable fact of the value part.
                    let part = match &assign.fact.value {
                        super::task::LValue::None => None,
                        super::task::LValue::Part { part, .. } => Some(*part),
                    };
                    extra.extend_from_slice(relaxed.facts_of(assign.fact.var, part));
                }
                ground &= extra.len() <= before + 1;
            }
            if ground && bounded {
                kept[step] = true;
                core_extra.extend_from_slice(&extra[first..]);
            } else {
                *given_up += u64::from(self.schema_costs[plan.bindings.steps()[step - 1] as usize]);
            }
            if !self.causal || !bounded || schema.assigns.is_empty() {
                continue;
            }
            // The step's ground instance is one of its schema's actions
            // whose effects and conditions are all admitted. Those become
            // free actions; the step's effects are no longer free facts.
            *stamp += 1;
            let mark = *stamp;
            for &fact in &extra[first..] {
                fact_mark[fact] = mark;
            }
            let mut conditions_known = true;
            scratch_facts.clear();
            for condition in &schema.conditions {
                if !relaxed.admitted_into(
                    ctx,
                    plan,
                    step,
                    condition,
                    self.admit_limit,
                    admit,
                    scratch_facts,
                ) {
                    conditions_known = false;
                    break;
                }
            }
            if conditions_known {
                for &fact in scratch_facts.iter() {
                    cond_mark[fact] = mark;
                }
            }
            let schema_index = plan.bindings.steps()[step - 1];
            // Every effect is tried as the entry point: a ground action lacks
            // the `none` writes its own value writes override, so no single
            // assignment is an effect of all the step's instances.
            for &fact in &extra[first..] {
                for &action in relaxed.task.achievers(fact) {
                    if action_mark[action] == mark || relaxed.schema_of[action] != schema_index {
                        continue;
                    }
                    action_mark[action] = mark;
                    if relaxed
                        .task
                        .effects(action)
                        .iter()
                        .all(|&e| fact_mark[e] == mark)
                        && (!conditions_known
                            || relaxed
                                .task
                                .preconditions(action)
                                .iter()
                                .all(|&c| cond_mark[c] == mark))
                    {
                        zeroed.push(action);
                    }
                }
            }
            extra.truncate(first);
        }
        members.clear();
        ends.clear();
        goal_consumer.clear();
        for open in plan.opens.iter() {
            let fact = ctx.condition(plan, open.consumer(), open.cond);
            let before = members.len();
            if relaxed.admitted_into(
                ctx,
                plan,
                open.consumer(),
                fact,
                self.admit_limit,
                admit,
                members,
            ) {
                if members.len() == before {
                    return false;
                }
                ends.push(members.len());
                goal_consumer.push(open.consumer());
            }
        }
        true
    }

    /// LM-cut on the prepared node, under the schema costs or `residual`.
    pub(crate) fn run(&self, residual: Option<&[u32]>) -> Option<CutResult> {
        let relaxed = &self.relaxed;
        let mut scratch = self.scratch.borrow_mut();
        let Scratch {
            workspace,
            extra,
            members,
            ends,
            decreases,
            zeroed,
            ..
        } = &mut *scratch;
        decreases.clear();
        if let Some(residual) = residual {
            for (schema, (&left, &full)) in residual.iter().zip(&self.schema_costs).enumerate() {
                if left < full {
                    decreases.extend(
                        relaxed.actions_of[schema]
                            .iter()
                            .map(|&action| (action as usize, left)),
                    );
                }
            }
        }
        decreases.extend(zeroed.iter().map(|&action| (action, 0)));
        if let Some(fd) = &self.fd {
            return fd.evaluate(extra, decreases, members, ends);
        }
        relaxed
            .task
            .evaluate_in(workspace, extra, decreases, members, ends)
    }

    /// A bound that gives up the steps whose effects are not yet ground,
    /// for the prepared node.
    ///
    /// Let `K` be the committed steps whose every assignment admits at most
    /// one ground fact, and `U` the others. In a linearised solution, drop
    /// the steps of `K` and ignore deletes: what is left, the new steps and
    /// the instances of `U`, is a relaxed plan from the initial facts and
    /// `K`'s effects that reaches every condition of `K`'s steps and of the
    /// goal. So LM-cut on the conditions of `K` that are open or linked from
    /// `U` is at most `cost(N) + cost(U)`. Returns that value less
    /// `cost(U)`, scaled, or `None` when `U` is empty or it is not positive.
    /// Unlike [`Cuts::run`], a step of `U` supplies one ground effect per
    /// assignment, not every effect its bindings allow.
    pub(crate) fn ground_core(&self, ctx: &Ctx, plan: &Plan) -> Option<u64> {
        let relaxed = &self.relaxed;
        let mut scratch = self.scratch.borrow_mut();
        let Scratch {
            workspace,
            admit,
            members,
            ends,
            kept,
            core_extra,
            given_up,
            goal_consumer,
            core_members,
            core_ends,
            ..
        } = &mut *scratch;
        if *given_up == 0 {
            return None;
        }
        let keeps = |step: usize| step == super::plan::GOAL_ID || kept[step];
        core_members.clear();
        core_ends.clear();
        let mut begin = 0;
        for (&end, &consumer) in ends.iter().zip(goal_consumer.iter()) {
            if keeps(consumer) {
                core_members.extend_from_slice(&members[begin..end]);
                core_ends.push(core_members.len());
            }
            begin = end;
        }
        for link in crate::chain::iter(&plan.links) {
            if link.assign == super::plan::FROM_INIT
                || keeps(link.producer())
                || !keeps(link.consumer())
            {
                continue;
            }
            let fact = ctx.condition(plan, link.consumer(), link.cond);
            let before = core_members.len();
            if relaxed.admitted_into(
                ctx,
                plan,
                link.consumer(),
                fact,
                self.admit_limit,
                admit,
                core_members,
            ) && core_members.len() > before
            {
                core_ends.push(core_members.len());
            }
        }
        let value = match &self.fd {
            Some(fd) => fd.evaluate(core_extra, &[], core_members, core_ends)?.value,
            None => {
                relaxed
                    .task
                    .evaluate_in(workspace, core_extra, &[], core_members, core_ends)?
                    .value
            }
        };
        value.checked_sub(*given_up).filter(|&v| v > 0)
    }

    /// `LMCUT`: the cut component under the schema costs.
    pub fn lmcut(&self, ctx: &Ctx, plan: &Plan) -> f32 {
        match self.evaluate(ctx, plan, None) {
            Some(result) => unscale(result.value),
            None => f32::INFINITY,
        }
    }
}

/// A cost partition of the token landmarks.
pub struct Partition {
    /// The landmarks' bound, scaled.
    pub value: u64,
    /// Scaled cost left per schema.
    pub residual: Vec<u32>,
    /// Each landmark and the weight it was given.
    pub landmarks: Vec<(Deficiency, u32)>,
}

/// Prices the token landmarks under `schema_costs` (scaled, per schema).
///
/// A deficiency `k` of `(var, part)` is the landmark `Σ_o a_o·Y_o >= k`
/// over the steps a solution adds, where `a_o` is the number of value
/// assignments of `o`'s schema to `(var, part)`
/// (`docs/lifted-fdr-tlmcut.md`, L3). It is given the weight
/// `w = min_o cost(o) / a_o` over schemas with a reachable ground action
/// (`live`, per schema), adds `k·w`, and takes `a_o·w` from each such
/// schema: a feasible dual of
/// the landmark LP, so the sum is a lower bound under `schema_costs` and
/// what remains can be spent by another bound (L4). Integer division only
/// lowers `w`. `None`: a deficiency has no reachable producer, so the plan
/// has no solution.
pub fn token_partition(
    tokens: &Tokens,
    live: &[bool],
    schema_costs: &[u32],
    groups: &[Deficiency],
) -> Option<Partition> {
    let mut residual = schema_costs.to_vec();
    let mut value = 0u64;
    let mut landmarks = Vec::with_capacity(groups.len());
    for group in groups {
        let writers: Vec<(u32, u32)> = tokens
            .writers(group.var, group.part)
            .filter(|(schema, _)| live[*schema as usize])
            .collect();
        let weight = writers
            .iter()
            .map(|&(schema, a)| residual[schema as usize] / a)
            .min()?;
        value += u64::from(group.k) * u64::from(weight);
        for &(schema, a) in &writers {
            residual[schema as usize] -= a * weight;
        }
        landmarks.push((group.clone(), weight));
    }
    Some(Partition {
        value,
        residual,
        landmarks,
    })
}

/// Everything the admissible rankings compute for one plan.
pub(crate) struct Bounds {
    /// `C(c)`, scaled.
    #[cfg_attr(not(test), allow(dead_code))]
    pub lmcut: u64,
    /// `max(C(c), T(c) + C(c − c_T))`, scaled.
    pub tlmcut: u64,
    /// The cuts of both LM-cut runs.
    pub cuts: Vec<crate::lmcut::Cut>,
    /// The token landmarks.
    pub groups: Vec<Deficiency>,
}

/// `TLMCUT = max(C(c), T(c) + C(c − c_T))`: LM-cut, or the token landmarks
/// plus LM-cut on the costs they leave. `None` when either proves the plan
/// has no solution. Without a token deficiency the two terms coincide and
/// one LM-cut pass is run.
pub(crate) fn bounds(cuts: &Cuts, tokens: &Tokens, ctx: &Ctx, plan: &Plan) -> Option<Bounds> {
    let relaxed = cuts.relaxed();
    if !cuts.prepare(ctx, plan) {
        return None;
    }
    let plain = cuts.run(None)?;
    let mut groups = tokens.deficiencies(ctx, plan, &[], true);
    if cuts.cover {
        groups.extend(tokens.coverage(ctx, plan));
    }
    let alt = if cuts.alt {
        alternations(ctx, plan)
    } else {
        Vec::new()
    };
    if !alt.is_empty() {
        let (mut residual, mut value) = if groups.is_empty() {
            (cuts.schema_costs().to_vec(), 0)
        } else {
            let partition = token_partition(tokens, relaxed.live(), cuts.schema_costs(), &groups)?;
            (partition.residual, partition.value)
        };
        value += alternation_partition(ctx, relaxed, &mut residual, &alt)?;
        let rest = cuts.run(Some(&residual))?;
        let mut all = plain.cuts;
        all.extend(rest.cuts);
        return Some(Bounds {
            lmcut: plain.value,
            tlmcut: plain.value.max(value + rest.value),
            cuts: all,
            groups,
        });
    }
    if groups.is_empty() {
        return Some(Bounds {
            lmcut: plain.value,
            tlmcut: plain.value,
            cuts: plain.cuts,
            groups,
        });
    }
    let partition = token_partition(tokens, relaxed.live(), cuts.schema_costs(), &groups)?;
    let rest = cuts.run(Some(&partition.residual))?;
    let mut all = plain.cuts;
    all.extend(rest.cuts);
    Some(Bounds {
        lmcut: plain.value,
        tlmcut: plain.value.max(partition.value + rest.value),
        cuts: all,
        groups,
    })
}

/// Alternation landmarks: for each ground state-variable instance `u`, a
/// lower bound on the writes to `u` that the steps a solution adds must make.
///
/// The committed steps that read `u` (a condition on it, prevails included)
/// or certainly write it give *nodes*: the value `u` must hold before a
/// reader, and the value it holds after a writer; the initial value comes
/// first and a goal value last. Along any chain of nodes that every solution
/// orders as listed, each consecutive pair with provably different values
/// needs a write to `u` strictly between them, and the intervals of one
/// chain are disjoint, so the chain's number of changes `C` is a lower bound
/// on the writes to `u`. At most `W` of them are committed: the committed
/// assignments that may write `u` (a writer node's own change is one of
/// these). So the new steps write `u` at least `C - W` times, and as each
/// assignment writes one instance, the bounds of the instances of one
/// variable add up. Returns `(variable, k)` with `k > 0`.
///
/// Only nodes whose instance is certainly `u` are used, and a change is
/// counted only between values that certainly differ; leaving either out
/// only shortens chains.
pub(crate) fn alternations(ctx: &Ctx, plan: &Plan) -> Vec<(u32, u32)> {
    use super::plan::{GOAL_ID, INIT_ID};
    use super::task::LValue;
    use crate::orderings::StepTime;
    use crate::terms::{Object, Term};
    type Value = Option<(u16, Vec<Option<Object>>)>;
    let b = &plan.bindings;
    let object = |t: Term, step: usize| match t {
        Term::Object(o) => Some(o),
        Term::Variable(_) => match b.binding(t, step) {
            Term::Object(o) => Some(o),
            Term::Variable(_) => None,
        },
    };
    let value = |v: &LValue, step: usize| -> Value {
        match v {
            LValue::None => None,
            LValue::Part { part, args } => {
                Some((*part, args.iter().map(|t| object(*t, step)).collect()))
            }
        }
    };
    let differ = |x: &Value, y: &Value| match (x, y) {
        (None, None) => false,
        (None, Some(_)) | (Some(_), None) => true,
        (Some((p, a)), Some((q, c))) => {
            p != q
                || a.iter()
                    .zip(c)
                    .any(|(m, n)| matches!((m, n), (Some(m), Some(n)) if m != n))
        }
    };
    // The instance a fact certainly names, if all its terms are bound.
    let instance = |f: &super::task::LFact, step: usize| -> Option<(u32, Vec<Object>)> {
        let objects: Option<Vec<Object>> = f.inv.iter().map(|t| object(*t, step)).collect();
        objects.map(|o| (f.var, o))
    };
    // Nodes per instance: (step, phase, value); phase 0 before the step,
    // 1 after it.
    #[allow(clippy::type_complexity)]
    let mut nodes: crate::fasthash::FastMap<(u32, Vec<Object>), Vec<(usize, u8, Value)>> =
        Default::default();
    for step in 1..=plan.num_steps() {
        let schema = ctx.schema_of(plan, step);
        for c in &schema.conditions {
            if let Some(u) = instance(c, step) {
                nodes
                    .entry(u)
                    .or_default()
                    .push((step, 0, value(&c.value, step)));
            }
        }
        for a in &schema.assigns {
            let Some(u) = instance(&a.fact, step) else {
                continue;
            };
            // A `none` write that the step's own value write to the same
            // instance overrides leaves the value, not `none`.
            let overridden = matches!(a.fact.value, LValue::None)
                && schema.assigns.iter().any(|o| {
                    !matches!(o.fact.value, LValue::None)
                        && instance(&o.fact, step).as_ref() == Some(&u)
                });
            if !overridden {
                nodes
                    .entry(u)
                    .or_default()
                    .push((step, 1, value(&a.fact.value, step)));
            }
        }
    }
    let spans = interval_changes(ctx, plan, &instance, &value, &differ);
    for u in spans.keys() {
        nodes.entry(u.clone()).or_default();
    }
    let mut out: Vec<(u32, u32)> = Vec::new();
    for ((var, objects), mut list) in nodes {
        let span = spans.get(&(var, objects.clone())).copied().unwrap_or(0);
        // Initial value, and a ground goal value.
        let init = ctx
            .init_by_var
            .get(&var)
            .and_then(|entries| entries.iter().find(|(inv, _)| *inv == objects))
            .map(|(_, v)| value(v, INIT_ID))
            .unwrap_or(None);
        list.push((INIT_ID, 0, init));
        for g in &ctx.task.goal {
            if g.var == var
                && g.ground()
                && instance(g, GOAL_ID).as_ref() == Some(&(var, objects.clone()))
            {
                list.push((GOAL_ID, 0, value(&g.value, GOAL_ID)));
            }
        }
        // `x` certainly precedes `y`.
        let precedes = |x: &(usize, u8, Value), y: &(usize, u8, Value)| -> bool {
            if x.0 == y.0 {
                return x.1 < y.1;
            }
            if x.0 == INIT_ID || y.0 == GOAL_ID {
                return true;
            }
            if y.0 == INIT_ID || x.0 == GOAL_ID {
                return false;
            }
            !plan
                .orderings
                .possibly_before(y.0, StepTime::AtEnd, x.0, StepTime::AtStart)
        };
        // Longest chain by changes: nodes in an order consistent with
        // `precedes` (repeatedly take a node with no unplaced predecessor).
        let n = list.len();
        let mut order: Vec<usize> = Vec::with_capacity(n);
        let mut placed = vec![false; n];
        while order.len() < n {
            let next = (0..n).find(|&i| {
                !placed[i] && (0..n).all(|j| placed[j] || j == i || !precedes(&list[j], &list[i]))
            });
            let Some(i) = next else { break };
            placed[i] = true;
            order.push(i);
        }
        if order.len() < n {
            continue;
        }
        let mut best = vec![0u32; n];
        let mut changes = 0;
        for (pos, &i) in order.iter().enumerate() {
            for &j in &order[..pos] {
                if precedes(&list[j], &list[i]) {
                    best[i] = best[i].max(best[j] + u32::from(differ(&list[j].2, &list[i].2)));
                }
            }
            changes = changes.max(best[i]);
        }
        let changes = changes.max(span);
        if changes == 0 {
            continue;
        }
        // Committed assignments that may write this instance.
        let committed = (1..=plan.num_steps())
            .map(|step| {
                ctx.schema_of(plan, step)
                    .assigns
                    .iter()
                    .filter(|a| {
                        a.fact.var == var
                            && a.fact
                                .inv
                                .iter()
                                .zip(&objects)
                                .all(|(t, o)| object(*t, step).is_none_or(|x| x == *o))
                    })
                    .count() as u32
            })
            .sum::<u32>();
        if changes > committed {
            match out.iter_mut().find(|(v, _)| *v == var) {
                Some((_, k)) => *k += changes - committed,
                None => out.push((var, changes - committed)),
            }
        }
    }
    out.sort_unstable();
    out
}

type AltValue = Option<(u16, Vec<Option<crate::terms::Object>>)>;
type AltInstance = (u32, Vec<crate::terms::Object>);

/// Interval bound on the changes of each instance `x`, for [`alternations`].
///
/// A causal link `P → C` on instance `u` with value `w` keeps `u = w` from
/// after `P` to before `C` in every solution. Links on one `u` whose values
/// certainly differ cover disjoint stretches, as do, with positive threats,
/// links from different producers (no writer of `u`, a producer included,
/// lies inside a link on `u`); so every solution orders them one after
/// another, each consumer at or before the next producer. Read another
/// instance `x` at each link's ends: `a` before `P` (the initial value for
/// the initial step), `b` before `C` (a goal value for the goal). Along any
/// order, the nodes `x_init, a_1, b_1, a_2, b_2, …` are at nondecreasing
/// times and consecutive pairs bound disjoint windows of steps, so each
/// certainly different pair needs its own write to `x`. Within the links
/// that is `Σ [a_i ≠ b_i]`; between them, at least `k − M`, `M` the most gaps
/// that can join equal values: a matching of predecessors (the initial value
/// and each `b`) to successors (each `a`), over-estimated by counting per
/// value, with an unknown value matching anything. The result is the
/// largest such bound over the `u` for each `x`.
fn interval_changes(
    ctx: &Ctx,
    plan: &Plan,
    instance: &dyn Fn(&super::task::LFact, usize) -> Option<AltInstance>,
    value: &dyn Fn(&super::task::LValue, usize) -> AltValue,
    differ: &dyn Fn(&AltValue, &AltValue) -> bool,
) -> crate::fasthash::FastMap<AltInstance, u32> {
    use super::plan::{GOAL_ID, INIT_ID};
    use crate::fasthash::FastMap;
    let mut out: FastMap<AltInstance, u32> = Default::default();
    // Per instance, links that are pairwise disjoint.
    let mut by_u: FastMap<AltInstance, Vec<(usize, usize, AltValue)>> = Default::default();
    for link in crate::chain::iter(&plan.links) {
        let (p, c) = (link.producer(), link.consumer());
        let f = ctx.condition(plan, c, link.cond);
        let Some(u) = instance(f, c) else { continue };
        let v = value(&f.value, c);
        let list = by_u.entry(u).or_default();
        if list
            .iter()
            .all(|(q, _, w)| differ(w, &v) || (ctx.positive && *q != p))
        {
            list.push((p, c, v));
        }
    }
    let conditions_of = |step: usize| -> &[super::task::LFact] {
        if step == GOAL_ID {
            &ctx.task.goal
        } else {
            &ctx.schema_of(plan, step).conditions
        }
    };
    // The value `x` certainly holds before `step`, if known.
    let read = |step: usize, x: &AltInstance| -> Option<AltValue> {
        if step == INIT_ID {
            let init = ctx
                .init_by_var
                .get(&x.0)
                .and_then(|entries| entries.iter().find(|(inv, _)| *inv == x.1))
                .map(|(_, v)| value(v, INIT_ID))
                .unwrap_or(None);
            return Some(init);
        }
        conditions_of(step)
            .iter()
            .find(|c| c.var == x.0 && instance(c, step).as_ref() == Some(x))
            .map(|c| value(&c.value, step))
    };
    let known = |v: &AltValue| {
        v.as_ref()
            .is_none_or(|(_, args)| args.iter().all(Option::is_some))
    };
    for (u, links) in by_u {
        if links.len() < 2 {
            continue;
        }
        let mut xs: Vec<AltInstance> = Vec::new();
        for &(p, c, _) in &links {
            for step in [p, c] {
                if step == INIT_ID {
                    continue;
                }
                for cond in conditions_of(step) {
                    if let Some(x) = instance(cond, step) {
                        if x != u && !xs.contains(&x) {
                            xs.push(x);
                        }
                    }
                }
            }
        }
        for x in xs {
            let k = links.len() as u32;
            let mut internal = 0u32;
            // Per known value: (predecessors, successors); then unknowns.
            let mut counts: Vec<(AltValue, u32, u32)> = Vec::new();
            let (mut wild_pred, mut wild_succ) = (0u32, 0u32);
            let mut tally = |v: Option<AltValue>, pred: bool| match v {
                Some(v) if known(&v) => match counts.iter_mut().find(|(w, _, _)| *w == v) {
                    Some(entry) => {
                        if pred {
                            entry.1 += 1
                        } else {
                            entry.2 += 1
                        }
                    }
                    None => counts.push((v, u32::from(pred), u32::from(!pred))),
                },
                _ => {
                    if pred {
                        wild_pred += 1
                    } else {
                        wild_succ += 1
                    }
                }
            };
            tally(read(INIT_ID, &x), true);
            for &(p, c, _) in &links {
                let (a, b) = (read(p, &x), read(c, &x));
                if let (Some(a), Some(b)) = (&a, &b) {
                    internal += u32::from(differ(a, b));
                }
                tally(b, true);
                tally(a, false);
            }
            let matched =
                counts.iter().map(|(_, l, r)| (*l).min(*r)).sum::<u32>() + wild_pred + wild_succ;
            let bound = internal + k - matched.min(k);
            if bound > 0 {
                let entry = out.entry(x).or_insert(0);
                *entry = (*entry).max(bound);
            }
        }
    }
    out
}

/// Prices the alternation landmarks on `residual` (scaled, per schema) as
/// [`token_partition`] prices token landmarks: `Σ_o a_o·Y_o >= k` over the
/// added steps, `a_o` the number of assignments of `o`'s schema to the
/// variable. Returns the value; `None` when a landmark has no reachable
/// writer.
fn alternation_partition(
    ctx: &Ctx,
    relaxed: &Relaxed,
    residual: &mut [u32],
    landmarks: &[(u32, u32)],
) -> Option<u64> {
    let mut value = 0u64;
    for &(var, k) in landmarks {
        let writers: Vec<(usize, u32)> = ctx
            .task
            .schemas
            .iter()
            .enumerate()
            .filter(|(schema, _)| relaxed.has_producer(*schema as u32))
            .map(|(schema, s)| {
                (
                    schema,
                    s.assigns.iter().filter(|a| a.fact.var == var).count() as u32,
                )
            })
            .filter(|&(_, a)| a > 0)
            .collect();
        let weight = writers
            .iter()
            .map(|&(schema, a)| residual[schema] / a)
            .min()?;
        value += u64::from(k) * u64::from(weight);
        for &(schema, a) in &writers {
            residual[schema] -= a * weight;
        }
    }
    Some(value)
}

/// The `TLMCUT` ranking of a plan; infinite when it has no solution.
pub fn tlmcut(cuts: &Cuts, tokens: &Tokens, ctx: &Ctx, plan: &Plan) -> f32 {
    let Some(found) = bounds(cuts, tokens, ctx, plan) else {
        return f32::INFINITY;
    };
    let core = if cuts.core {
        cuts.ground_core(ctx, plan).unwrap_or(0)
    } else {
        0
    };
    let h = unscale(found.tlmcut.max(core));
    if !cuts.seq {
        return h;
    }
    match cuts.seq_lp(ctx, plan).value(cuts.relaxed(), ctx, plan) {
        Some(v) if v.is_infinite() => f32::INFINITY,
        Some(v) => h.max(lp_ceil(v)),
        None => h,
    }
}

impl Cuts {
    /// The incremental net-change LP, built on first use.
    pub(crate) fn seq_lp(&self, ctx: &Ctx, plan: &Plan) -> &super::oclp::SeqLp {
        self.seq_lp.get_or_init(|| {
            let net = self
                .net_change
                .get_or_init(|| super::oclp::NetChange::new(self.relaxed()));
            super::oclp::SeqLp::new(net, self.relaxed(), ctx, plan, self.seq_cond)
        })
    }

    /// Before expanding `plan`: keep its net-change LP for its children.
    pub(crate) fn begin_expansion(&self, ctx: &Ctx, plan: &Plan) {
        if self.seq {
            self.seq_lp(ctx, plan).begin(self.relaxed(), ctx, plan);
        }
    }
}

/// An LP bound (scaled) rounded up to a whole cost. The solver's value can
/// sit slightly above the true optimum, and near zero (a plan's LP value
/// less its cost) a relative tolerance cannot absorb that: allow an absolute
/// millionth of a cost unit.
pub(crate) fn lp_ceil(value: f64) -> f32 {
    (value / f64::from(SCALE) - 1e-6).ceil().max(0.0) as f32
}

/// The `OCLP` ranking of a plan: the LP optimum over the landmarks of
/// [`bounds`], rounded up to a whole cost; infinite when it has no solution.
pub fn oclp(cuts: &Cuts, tokens: &Tokens, ctx: &Ctx, plan: &Plan) -> f32 {
    let Some(found) = bounds(cuts, tokens, ctx, plan) else {
        return f32::INFINITY;
    };
    // `bounds` has already shown every token landmark has a producer, so
    // a missing value is a solver failure: fall back on `TLMCUT`.
    let floor = unscale(found.tlmcut);
    match super::oclp::oclp(cuts.relaxed(), tokens, &found.cuts, &found.groups) {
        Some(value) => lp_ceil(value).max(floor),
        None => floor,
    }
}

/// The `OCSEQ` ranking of a plan ([`super::oclp::ocseq`]); infinite when it
/// has no solution. Falls back on `TLMCUT` when the LP is too large or the
/// solver fails.
pub fn ocseq(cuts: &Cuts, tokens: &Tokens, ctx: &Ctx, plan: &Plan) -> f32 {
    let Some(found) = bounds(cuts, tokens, ctx, plan) else {
        return f32::INFINITY;
    };
    let floor = unscale(found.tlmcut);
    let net = cuts
        .net_change
        .get_or_init(|| super::oclp::NetChange::new(cuts.relaxed()));
    match super::oclp::ocseq(
        net,
        cuts.relaxed(),
        tokens,
        &found.cuts,
        &found.groups,
        ctx,
        plan,
    ) {
        Some(value) if value.is_infinite() => f32::INFINITY,
        Some(value) => lp_ceil(value).max(floor),
        None => floor,
    }
}
