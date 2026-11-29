//! A sound dead-plan test for lifted plans (`POTOROO_LFDR_DEADH2`,
//! `docs/dead-plans.md`, "Lifted plans").
//!
//! The test asks which *pairs* of plan-execution conditions can hold together
//! at some point of some execution that respects the partial plan. Its
//! objects are:
//!
//! * the ground facts of the task (`var(ō) = value`, from the relaxed
//!   grounding [`super::relaxed`]);
//! * an *executed* marker per committed step (not yet / done);
//! * an *open* marker per ground instance of each causal link (open from the
//!   moment its producer runs, closed when its consumer runs; links from the
//!   initial state start open).
//!
//! The moves are the task's ground actions (steps a completion adds) and,
//! for each committed step, its *copies*: the ground actions its schema and
//! bindings allow. A copy needs every step ordered before it executed and
//! its own step not yet executed, and marks the step executed. A producer
//! copy opens the link instance it produces; a consumer copy needs the
//! instance it consumes open and closes it. Any move that writes the
//! instance's variable (any value with positive threats, another value
//! otherwise), other than the link's own producer and consumer, needs every
//! such link instance closed. Pair reachability is propagated in the h^2
//! manner (Haslum & Geffner 2000) over these objects, with bit rows. The plan
//! is dead when some pair of goal conditions (task goals, every step
//! executed) is never reachable.
//!
//! Relation to the compilation: these moves are exactly the operators of the
//! Bercher, Geier & Biundo (KI 2013) compilation with links as guards, which
//! the ground test builds as a task ([`crate::fdr_pocl`]'s `dead_check.rs`);
//! here no task is built, the rules run on the plan's own structures. For a
//! lifted plan three relaxations keep it sound for every grounding:
//!
//! * a step is the set of its consistent ground copies (each a separate move;
//!   one of them runs). Bindings shrink the set only soundly: bound
//!   variables, class domains, codesignation within the step and
//!   non-codesignation within the step. Codesignation *across* steps is not
//!   enforced;
//! * each ground instance of a link has its own open marker. Copies of
//!   producer and consumer are filtered to those that produce or consume an
//!   instance the other side can (arc consistency over the links);
//! * a link from the initial state whose condition admits several initial
//!   facts starts with all of them open, and a free *choice* move (only
//!   once) closes all but one: every real completion makes that choice
//!   first.
//!
//! A step with more than [`COPY_CAP`] copies is left out with every link it
//! touches (its executed goal and its ordering preconditions go with it;
//! orderings through it stay, since the closure is used), and so is a link
//! from the initial state with more than [`CHOICE_CAP`] instances. Both only
//! relax. Above the work cap the plan is kept.

use std::cell::{Cell, RefCell};

use crate::fasthash::FastMap;
use crate::orderings::StepTime;
use crate::terms::{Object, Term, Variable};

use super::binds::Resolved;
use super::plan::{Ctx, Link, Plan, FROM_INIT, GOAL_ID, INIT_ID};
use super::relaxed::{GroundFact, Relaxed};
use super::task::LValue;

/// Where the test runs (`POTOROO_LFDR_DEADH2=pop|gen|shadow`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// On every popped plan before it is expanded.
    Pop,
    /// On every generated child after it is ranked; a dead child is dropped.
    Gen,
    /// At pop, only recording the verdict and checking, when a plan is
    /// returned, that none of its ancestors was flagged.
    Shadow,
}

impl Mode {
    pub fn from_env() -> Option<Mode> {
        match std::env::var("POTOROO_LFDR_DEADH2").ok()?.as_str() {
            "pop" => Some(Mode::Pop),
            "gen" => Some(Mode::Gen),
            "shadow" => Some(Mode::Shadow),
            _ => None,
        }
    }
}

/// Most copies a committed step may have before it is left out.
pub const COPY_CAP: usize = 4096;
/// Most initial facts a link from the initial state may choose among.
pub const CHOICE_CAP: usize = 4;
/// No fact: an assignment a ground action overrides.
const NONE: u32 = u32::MAX;

/// The plan-independent tables.
pub struct Static {
    /// Facts, grouped so that each variable instance is a contiguous range.
    facts: usize,
    /// Per instance: its first fact; one entry more than instances.
    inst_lo: Vec<u32>,
    inst_of: Vec<u32>,
    /// Per ground action: preconditions (sorted), effects, instances
    /// written, the fact of each schema condition (in schema order), the fact
    /// of each assignment ([`NONE`] when overridden).
    pre: Flat,
    eff: Flat,
    writes: Flat,
    cond: Flat,
    assign: Flat,
    args: Vec<Box<[Object]>>,
    /// Ground actions per schema, and per schema variable and object.
    by_schema: Vec<Vec<u32>>,
    index: Vec<Vec<FastMap<Object, Vec<u32>>>>,
    /// Per instance: `(action, fact written)`.
    writers: Vec<Vec<(u32, u32)>>,
    init: Vec<u32>,
    is_init: Vec<bool>,
    /// Per task goal: its fact; `None` when it is not ground or no plan
    /// reaches it.
    goals: Vec<Option<u32>>,
    /// A ground goal no plan reaches.
    unreachable_goal: bool,
}

/// Lists in one vector.
#[derive(Default)]
struct Flat {
    items: Vec<u32>,
    at: Vec<u32>,
}

impl Flat {
    fn push(&mut self, list: impl IntoIterator<Item = u32>) {
        if self.at.is_empty() {
            self.at.push(0);
        }
        self.items.extend(list);
        self.at.push(self.items.len() as u32);
    }

    #[inline]
    fn get(&self, i: usize) -> &[u32] {
        &self.items[self.at[i] as usize..self.at[i + 1] as usize]
    }

    fn len(&self) -> usize {
        self.at.len().saturating_sub(1)
    }

    fn clear(&mut self) {
        self.items.clear();
        self.at.clear();
        self.at.push(0);
    }
}

impl Static {
    /// The tables of `relaxed`, which must keep its action arguments.
    pub fn new(ctx: &Ctx, relaxed: &Relaxed) -> Static {
        let task = &relaxed.task;
        let num = task.num_facts();
        assert_eq!(
            relaxed.action_args.len(),
            task.num_actions(),
            "the relaxed task keeps action arguments"
        );
        // Instances: fact 0 (always true) alone, then by (var, inv).
        let mut inst_key: FastMap<(u32, Vec<Object>), u32> = Default::default();
        let mut inst_of_relaxed = vec![0u32; num];
        let mut count: Vec<u32> = vec![1];
        for (id, slot) in inst_of_relaxed.iter_mut().enumerate().skip(1) {
            let fact = relaxed.fact(id).expect("a fact");
            let next = count.len() as u32;
            let inst = *inst_key.entry((fact.var, fact.inv.clone())).or_insert(next);
            if inst == next {
                count.push(0);
            }
            count[inst as usize] += 1;
            *slot = inst;
        }
        let mut inst_lo = Vec::with_capacity(count.len() + 1);
        let mut total = 0u32;
        for &c in &count {
            inst_lo.push(total);
            total += c;
        }
        inst_lo.push(total);
        let mut fill = inst_lo.clone();
        let mut map = vec![0u32; num];
        let mut inst_of = vec![0u32; num];
        for id in 0..num {
            let inst = inst_of_relaxed[id] as usize;
            map[id] = fill[inst];
            inst_of[fill[inst] as usize] = inst as u32;
            fill[inst] += 1;
        }
        let mut st = Static {
            facts: num,
            inst_lo,
            inst_of,
            pre: Flat::default(),
            eff: Flat::default(),
            writes: Flat::default(),
            cond: Flat::default(),
            assign: Flat::default(),
            args: relaxed.action_args.clone(),
            by_schema: vec![Vec::new(); ctx.task.schemas.len()],
            index: ctx
                .task
                .schemas
                .iter()
                .map(|s| (0..s.var_count).map(|_| FastMap::default()).collect())
                .collect(),
            writers: vec![Vec::new(); count.len()],
            init: relaxed.initial.iter().map(|&f| map[f]).collect(),
            is_init: vec![false; num],
            goals: Vec::new(),
            unreachable_goal: false,
        };
        for &f in &st.init {
            st.is_init[f as usize] = true;
        }
        for a in 0..task.num_actions() {
            let schema_index = relaxed.schema_of[a] as usize;
            let schema = &ctx.task.schemas[schema_index];
            st.pre.push(task.preconditions(a).iter().map(|&f| map[f]));
            st.eff.push(task.effects(a).iter().map(|&f| map[f]));
            let mut written: Vec<u32> = task
                .effects(a)
                .iter()
                .map(|&f| inst_of_relaxed[f])
                .collect();
            written.sort_unstable();
            written.dedup();
            for &f in task.effects(a) {
                st.writers[inst_of_relaxed[f] as usize].push((a as u32, map[f]));
            }
            st.writes.push(written);
            // Assignment facts from the arguments, as the grounding makes them.
            let args = &relaxed.action_args[a];
            let object = |t: &Term| match t {
                Term::Object(o) => *o,
                Term::Variable(v) => args[(v.0 - schema.var_base) as usize],
            };
            let ground_fact = |f: &super::task::LFact| GroundFact {
                var: f.var,
                inv: f.inv.iter().map(object).collect(),
                value: match &f.value {
                    LValue::None => None,
                    LValue::Part { part, args } => Some((*part, args.iter().map(object).collect())),
                },
            };
            st.cond.push(
                schema
                    .conditions
                    .iter()
                    .map(|f| relaxed.fact_id(&ground_fact(f)).map_or(NONE, |id| map[id])),
            );
            let ground: Vec<GroundFact> = schema
                .assigns
                .iter()
                .map(|x| ground_fact(&x.fact))
                .collect();
            st.assign.push(ground.iter().map(|w| {
                let overridden = w.value.is_none()
                    && ground
                        .iter()
                        .any(|o| o.value.is_some() && o.var == w.var && o.inv == w.inv);
                match relaxed.fact_id(w) {
                    Some(id) if !overridden => map[id],
                    _ => NONE,
                }
            }));
            st.by_schema[schema_index].push(a as u32);
            for (i, &o) in args.iter().enumerate() {
                st.index[schema_index][i]
                    .entry(o)
                    .or_default()
                    .push(a as u32);
            }
        }
        let mut unreachable = false;
        st.goals = ctx
            .task
            .goal
            .iter()
            .map(|g| {
                if !g.ground() {
                    return None;
                }
                let fact = GroundFact {
                    var: g.var,
                    inv: g.inv.iter().map(|t| t.as_object()).collect(),
                    value: match &g.value {
                        LValue::None => None,
                        LValue::Part { part, args } => {
                            Some((*part, args.iter().map(|t| t.as_object()).collect()))
                        }
                    },
                };
                let id = relaxed.fact_id(&fact).map(|id| map[id]);
                unreachable |= id.is_none();
                id
            })
            .collect();
        st.unreachable_goal = unreachable;
        st
    }

    pub fn num_facts(&self) -> usize {
        self.facts
    }

    pub fn num_actions(&self) -> usize {
        self.pre.len()
    }

    /// The ground copies of `step` its bindings allow, or `None` beyond
    /// `cap`.
    #[inline(never)]
    fn copies(&self, ctx: &Ctx, plan: &Plan, step: usize, cap: usize) -> Option<Vec<u32>> {
        let schema_index = plan.bindings.steps()[step - 1] as usize;
        let schema = &ctx.task.schemas[schema_index];
        let b = &plan.bindings;
        let terms: Vec<Resolved> = (0..schema.var_count)
            .map(|i| b.resolve(Term::Variable(Variable(schema.var_base + i)), step))
            .collect();
        let mut source: &[u32] = &self.by_schema[schema_index];
        for (i, t) in terms.iter().enumerate() {
            if let Resolved::Object(o) = t {
                let list = self.index[schema_index][i]
                    .get(o)
                    .map_or(&[][..], |v| v.as_slice());
                if list.len() < source.len() {
                    source = list;
                }
            }
        }
        // Pairs of positions that must differ: distinct classes of the step.
        let mut apart: Vec<(usize, usize)> = Vec::new();
        for (i, t) in terms.iter().enumerate() {
            if let Resolved::Class(k) = t {
                let distinct = b.distinct(*k);
                for (j, u) in terms.iter().enumerate().take(i) {
                    if let Resolved::Class(m) = u {
                        if distinct.contains(m) {
                            apart.push((j, i));
                        }
                    }
                }
            }
        }
        let mut out = Vec::new();
        'actions: for &a in source {
            let args = &self.args[a as usize];
            for (i, t) in terms.iter().enumerate() {
                match t {
                    Resolved::Object(o) => {
                        if args[i] != *o {
                            continue 'actions;
                        }
                    }
                    Resolved::Class(k) => {
                        if !b.domain(*k).contains(args[i]) {
                            continue 'actions;
                        }
                        if terms[..i]
                            .iter()
                            .zip(args.iter())
                            .any(|(u, x)| u == t && *x != args[i])
                        {
                            continue 'actions;
                        }
                    }
                }
            }
            if apart.iter().any(|&(i, j)| args[i] == args[j]) {
                continue;
            }
            out.push(a);
            if out.len() > cap {
                return None;
            }
        }
        Some(out)
    }
}

/// Counters, for the statistics line.
#[derive(Default)]
pub struct Counters {
    pub checks: Cell<u64>,
    pub dead: Cell<u64>,
    pub over: Cell<u64>,
    pub micros: Cell<u64>,
    pub dropped_steps: Cell<u64>,
    pub dropped_links: Cell<u64>,
    pub choices: Cell<u64>,
    /// Links with two or more ground instances.
    pub multi: Cell<u64>,
    /// The test stopped (see [`DeadH2::is_dead`]), and plans not checked.
    pub off: Cell<bool>,
    pub skipped: Cell<u64>,
}

/// Checks after which the test stops when nine in ten were over the cap, or
/// (unless `POTOROO_LFDR_DEADH2_ADAPT=0`) fewer than one in a hundred found a
/// dead plan.
pub const ADAPT_SAMPLE: u64 = 1000;

/// The outcome of one check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Dead,
    Alive,
    /// The work cap was reached: kept.
    Over,
}

/// The test with its tables, buffers and counters.
pub struct DeadH2 {
    pub mode: Mode,
    pub work: usize,
    /// [`COPY_CAP`] and [`CHOICE_CAP`] (smaller in tests, to exercise the
    /// fallbacks).
    pub copy_cap: usize,
    pub choice_cap: usize,
    /// Stop after a sample with too few dead plans ([`ADAPT_SAMPLE`]).
    pub adapt: bool,
    pub stat: Static,
    pub counters: Counters,
    scratch: RefCell<Scratch>,
    /// Shadow lineage: the parent of each ranked plan id, and the ids called
    /// dead.
    parents: RefCell<Vec<u32>>,
    flagged: RefCell<crate::fasthash::FastSet<u32>>,
}

#[derive(Default)]
struct Scratch {
    rows: Vec<u64>,
    diag: Vec<u64>,
    keep: Vec<u64>,
    extra: Vec<Vec<u32>>,
    touched: Vec<u32>,
    dpre: Flat,
    deff: Flat,
    dclob: Flat,
}

impl DeadH2 {
    pub fn new(ctx: &Ctx, relaxed: &Relaxed, mode: Mode, work: usize) -> DeadH2 {
        DeadH2 {
            mode,
            work,
            copy_cap: COPY_CAP,
            choice_cap: CHOICE_CAP,
            adapt: std::env::var("POTOROO_LFDR_DEADH2_ADAPT").map_or(true, |v| v != "0"),
            stat: Static::new(ctx, relaxed),
            counters: Counters::default(),
            scratch: Default::default(),
            parents: Default::default(),
            flagged: Default::default(),
        }
    }

    /// Whether `plan` is proved dead (counted).
    pub fn is_dead(&self, ctx: &Ctx, plan: &Plan) -> bool {
        let c = &self.counters;
        if c.off.get() {
            c.skipped.set(c.skipped.get() + 1);
            return false;
        }
        // Rows alone over the cap, or, after a sample, nine checks in ten
        // over it or fewer than one in a hundred finding a dead plan: the
        // test does not pay here and stops (keeping every plan).
        let facts = self.stat.facts;
        let sampled = c.checks.get() == ADAPT_SAMPLE;
        if facts * facts.div_ceil(64) > self.work
            || (sampled && c.over.get() * 10 >= ADAPT_SAMPLE * 9)
            || (sampled && self.adapt && c.dead.get() * 100 < ADAPT_SAMPLE)
        {
            c.off.set(true);
            return false;
        }
        let started = std::time::Instant::now();
        let verdict = self.check(ctx, plan, self.work);
        c.micros
            .set(c.micros.get() + started.elapsed().as_micros() as u64);
        c.checks.set(c.checks.get() + 1);
        match verdict {
            Verdict::Dead => {
                c.dead.set(c.dead.get() + 1);
                true
            }
            Verdict::Alive => false,
            Verdict::Over => {
                c.over.set(c.over.get() + 1);
                false
            }
        }
    }

    /// Shadow lineage: `child` was ranked as a child of `parent`.
    pub fn record_parent(&self, child: u32, parent: u32) {
        let mut parents = self.parents.borrow_mut();
        let i = child as usize;
        if parents.len() <= i {
            parents.resize(i + 1, u32::MAX);
        }
        parents[i] = parent;
    }

    pub fn flag(&self, id: u32) {
        self.flagged.borrow_mut().insert(id);
    }

    /// Shadow lineage at a solution found from the plan ranked `id`: the
    /// number of plans on its chain and how many were called dead.
    pub fn chain_report(&self, id: u32) -> (usize, usize) {
        let parents = self.parents.borrow();
        let flagged = self.flagged.borrow();
        let (mut len, mut hit) = (0, 0);
        let mut cur = id;
        loop {
            len += 1;
            hit += usize::from(flagged.contains(&cur));
            match parents.get(cur as usize) {
                Some(&p) if p != u32::MAX => cur = p,
                _ => break,
            }
        }
        (len, hit)
    }

    /// The test on `plan` within `work` word operations.
    pub fn check(&self, ctx: &Ctx, plan: &Plan, work: usize) -> Verdict {
        self.check_with(ctx, plan, work, None)
    }

    /// As [`DeadH2::check`]; `inspect` sees the moves, fact count, initial
    /// facts and goals before the fixpoint runs (for tests).
    #[allow(clippy::type_complexity)]
    fn check_with(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        work: usize,
        inspect: Option<&mut dyn FnMut(&Ops, usize, &[u32], &[u32])>,
    ) -> Verdict {
        let st = &self.stat;
        let positive = ctx.positive;
        let n = plan.num_steps();
        let c = &self.counters;
        // Copies per step; `None`: left out.
        let mut copies: Vec<Option<Vec<u32>>> = vec![None; n + 1];
        for (s, slot) in copies.iter_mut().enumerate().skip(1) {
            match st.copies(ctx, plan, s, self.copy_cap) {
                Some(list) if list.is_empty() => return Verdict::Dead,
                Some(list) => *slot = Some(list),
                None => c.dropped_steps.set(c.dropped_steps.get() + 1),
            }
        }
        let links: Vec<Link> = crate::chain::iter(&plan.links).copied().collect();
        let kept = |copies: &Vec<Option<Vec<u32>>>, step: usize| {
            step == INIT_ID || step == GOAL_ID || copies[step].is_some()
        };
        // Instances per link (sorted), filtering copies until stable.
        let mut phi: Vec<Option<Vec<u32>>> = vec![None; links.len()];
        for _round in 0..8 {
            let mut changed = false;
            for (l, link) in links.iter().enumerate() {
                let (p, q) = (link.producer(), link.consumer());
                if !kept(&copies, p) || !kept(&copies, q) {
                    phi[l] = None;
                    continue;
                }
                let mut set: Vec<u32> = if q == GOAL_ID {
                    match st.goals[link.cond as usize] {
                        Some(f) => vec![f],
                        None => {
                            phi[l] = None;
                            continue;
                        }
                    }
                } else {
                    copies[q]
                        .as_ref()
                        .unwrap()
                        .iter()
                        .map(|&a| st.cond.get(a as usize)[link.cond as usize])
                        .collect()
                };
                set.sort_unstable();
                set.dedup();
                set.retain(|&f| f != NONE);
                if p == INIT_ID {
                    set.retain(|&f| st.is_init[f as usize]);
                } else {
                    let mut made: Vec<u32> = copies[p]
                        .as_ref()
                        .unwrap()
                        .iter()
                        .map(|&a| st.assign.get(a as usize)[link.assign as usize])
                        .collect();
                    made.sort_unstable();
                    made.dedup();
                    set.retain(|f| made.binary_search(f).is_ok());
                }
                if set.is_empty() {
                    return Verdict::Dead;
                }
                if q != GOAL_ID {
                    let list = copies[q].as_mut().unwrap();
                    let before = list.len();
                    list.retain(|&a| {
                        set.binary_search(&st.cond.get(a as usize)[link.cond as usize])
                            .is_ok()
                    });
                    changed |= list.len() != before;
                }
                if p != INIT_ID {
                    let list = copies[p].as_mut().unwrap();
                    let before = list.len();
                    list.retain(|&a| {
                        set.binary_search(&st.assign.get(a as usize)[link.assign as usize])
                            .is_ok()
                    });
                    changed |= list.len() != before;
                }
                phi[l] = Some(set);
            }
            if !changed {
                break;
            }
        }
        debug_assert!(links
            .iter()
            .all(|l| l.assign != FROM_INIT || l.producer() == INIT_ID));
        // Facts: the task's, then two per executed marker, choice marker and
        // link instance (value 0 then 1).
        let mut total = st.facts as u32;
        let mut done = vec![u32::MAX; n + 1];
        for s in 1..=n {
            if copies[s].is_some() {
                done[s] = total;
                total += 2;
            }
        }
        let mut choice = vec![u32::MAX; links.len()];
        let mut guard = vec![u32::MAX; links.len()];
        for (l, link) in links.iter().enumerate() {
            let Some(set) = &phi[l] else { continue };
            if set.len() > 1 {
                c.multi.set(c.multi.get() + 1);
            }
            if link.producer() == INIT_ID && set.len() > 1 {
                if set.len() > self.choice_cap {
                    phi[l] = None;
                    c.dropped_links.set(c.dropped_links.get() + 1);
                    continue;
                }
                c.choices.set(c.choices.get() + 1);
                choice[l] = total;
                total += 2;
            }
            guard[l] = total;
            total += 2 * set.len() as u32;
        }
        let total = total as usize;
        let guard_of = |l: usize, f: u32| -> Option<u32> {
            phi[l]
                .as_ref()
                .and_then(|set| set.binary_search(&f).ok())
                .map(|i| guard[l] + 2 * i as u32)
        };
        // Link instances by the variable instance they protect.
        let mut on_inst: FastMap<u32, Vec<(u32, u32, usize)>> = Default::default();
        for (l, set) in phi.iter().enumerate() {
            let Some(set) = set else { continue };
            for (i, &f) in set.iter().enumerate() {
                on_inst.entry(st.inst_of[f as usize]).or_default().push((
                    guard[l] + 2 * i as u32,
                    f,
                    l,
                ));
            }
        }
        let mut scratch = self.scratch.borrow_mut();
        let Scratch {
            rows,
            diag,
            keep,
            extra,
            touched,
            dpre,
            deff,
            dclob,
        } = &mut *scratch;
        // Threat preconditions of the task's actions.
        if extra.len() != st.num_actions() {
            extra.clear();
            extra.resize(st.num_actions(), Vec::new());
        }
        for &a in touched.iter() {
            extra[a as usize].clear();
        }
        touched.clear();
        for (&inst, list) in &on_inst {
            for &(a, v) in &st.writers[inst as usize] {
                for &(g, f, _) in list {
                    if positive || v != f {
                        if extra[a as usize].is_empty() {
                            touched.push(a);
                        }
                        extra[a as usize].push(g);
                    }
                }
            }
        }
        // Copies and choices.
        dpre.clear();
        deff.clear();
        dclob.clear();
        let mut pre = Vec::new();
        let mut eff = Vec::new();
        let mut clob = Vec::new();
        // Copies in an order consistent with the plan's orderings, so one
        // sweep of the fixpoint carries the executed markers along a chain.
        let mut order: Vec<usize> = (1..=n).collect();
        let preds: Vec<usize> = (0..=n)
            .map(|s| {
                if s == 0 {
                    return 0;
                }
                (1..=n)
                    .filter(|&t| {
                        t != s
                            && !plan.orderings.possibly_before(
                                s,
                                StepTime::AtEnd,
                                t,
                                StepTime::AtStart,
                            )
                    })
                    .count()
            })
            .collect();
        order.sort_by_key(|&s| preds[s]);
        for s in order {
            let Some(list) = &copies[s] else { continue };
            for &a in list {
                pre.clear();
                eff.clear();
                clob.clear();
                pre.extend_from_slice(st.pre.get(a as usize));
                eff.extend_from_slice(st.eff.get(a as usize));
                for &u in st.writes.get(a as usize) {
                    clob.push(u | 1 << 31);
                }
                #[allow(clippy::needless_range_loop)]
                for t in 1..=n {
                    if t != s
                        && done[t] != u32::MAX
                        && !plan
                            .orderings
                            .possibly_before(s, StepTime::AtEnd, t, StepTime::AtStart)
                    {
                        pre.push(done[t] + 1);
                    }
                }
                pre.push(done[s]);
                eff.push(done[s] + 1);
                clob.push(done[s]);
                let mut usable = true;
                for (l, link) in links.iter().enumerate() {
                    if phi[l].is_none() {
                        continue;
                    }
                    if link.consumer() == s {
                        match guard_of(l, st.cond.get(a as usize)[link.cond as usize]) {
                            Some(g) => {
                                pre.push(g + 1);
                                eff.push(g);
                                clob.push(g);
                            }
                            None => usable = false,
                        }
                    } else if link.producer() == s {
                        match guard_of(l, st.assign.get(a as usize)[link.assign as usize]) {
                            Some(g) => {
                                pre.push(g);
                                eff.push(g + 1);
                                clob.push(g);
                            }
                            None => usable = false,
                        }
                    }
                }
                if !usable {
                    continue;
                }
                for &f in st.eff.get(a as usize) {
                    if let Some(list) = on_inst.get(&st.inst_of[f as usize]) {
                        for &(g, phi_f, l) in list {
                            let link = &links[l];
                            if link.producer() != s
                                && link.consumer() != s
                                && (positive || f != phi_f)
                            {
                                pre.push(g);
                            }
                        }
                    }
                }
                pre.sort_unstable();
                pre.dedup();
                dpre.push(pre.iter().copied());
                deff.push(eff.iter().copied());
                dclob.push(clob.iter().copied());
            }
        }
        for (l, set) in phi.iter().enumerate() {
            if choice[l] == u32::MAX {
                continue;
            }
            let set = set.as_ref().unwrap();
            for i in 0..set.len() {
                dpre.push([choice[l]]);
                eff.clear();
                clob.clear();
                eff.push(choice[l] + 1);
                clob.push(choice[l]);
                for j in 0..set.len() {
                    if j != i {
                        eff.push(guard[l] + 2 * j as u32);
                        clob.push(guard[l] + 2 * j as u32);
                    }
                }
                deff.push(eff.iter().copied());
                dclob.push(clob.iter().copied());
            }
        }
        // Initial state and goals.
        let mut init: Vec<u32> = st.init.clone();
        if st.unreachable_goal {
            return Verdict::Dead;
        }
        let mut goals: Vec<u32> = st.goals.iter().flatten().copied().collect();
        for &d in &done[1..=n] {
            if d != u32::MAX {
                init.push(d);
                goals.push(d + 1);
            }
        }
        for (l, link) in links.iter().enumerate() {
            let Some(set) = &phi[l] else { continue };
            if choice[l] != u32::MAX {
                init.push(choice[l]);
            }
            let open = link.producer() == INIT_ID;
            for i in 0..set.len() {
                init.push(guard[l] + 2 * i as u32 + u32::from(open));
            }
        }
        goals.sort_unstable();
        goals.dedup();
        let ops = Ops {
            st,
            extra,
            dpre,
            deff,
            dclob,
        };
        if let Some(inspect) = inspect {
            inspect(&ops, total, &init, &goals);
        }
        match h2(total, &ops, &init, &goals, rows, diag, keep, work) {
            Some(true) => Verdict::Dead,
            Some(false) => Verdict::Alive,
            None => Verdict::Over,
        }
    }
}

impl Drop for DeadH2 {
    fn drop(&mut self) {
        if cfg!(test) {
            return;
        }
        let c = &self.counters;
        eprintln!(
            "lfdr-deadh2: mode {:?} facts {} actions {} checks {} dead {} over-limit {} time {} ms \
             dropped-steps {} dropped-links {} choices {} stopped {} skipped {}",
            self.mode,
            self.stat.facts,
            self.stat.num_actions(),
            c.checks.get(),
            c.dead.get(),
            c.over.get(),
            c.micros.get() / 1000,
            c.dropped_steps.get(),
            c.dropped_links.get(),
            c.choices.get(),
            c.off.get(),
            c.skipped.get()
        );
        if std::env::var_os("POTOROO_LFDR_DEADH2_PROF").is_some() {
            let p: Vec<u64> = PROF
                .iter()
                .map(|x| x.load(std::sync::atomic::Ordering::Relaxed))
                .collect();
            eprintln!(
                "lfdr-deadh2 prof: sweeps {} processed {} moves {} facts {} init {}",
                p[0], p[1], p[2], p[3], p[4]
            );
        }
    }
}

/// The moves of one check: the task's actions (with their threat
/// preconditions in `extra`), then the copies and choices.
struct Ops<'a> {
    st: &'a Static,
    extra: &'a [Vec<u32>],
    dpre: &'a Flat,
    deff: &'a Flat,
    /// Written ranges: an instance with bit 31 set, else a two-fact marker.
    dclob: &'a Flat,
}

impl Ops<'_> {
    fn len(&self) -> usize {
        self.st.num_actions() + self.dpre.len()
    }

    #[inline]
    fn pre(&self, o: usize) -> (&[u32], &[u32]) {
        let s = self.st.num_actions();
        if o < s {
            (self.st.pre.get(o), &self.extra[o])
        } else {
            (self.dpre.get(o - s), &[])
        }
    }

    #[inline]
    fn eff(&self, o: usize) -> &[u32] {
        let s = self.st.num_actions();
        if o < s {
            self.st.eff.get(o)
        } else {
            self.deff.get(o - s)
        }
    }

    /// Calls `f(lo, hi)` for each fact range the move writes.
    #[inline]
    fn clobber(&self, o: usize, mut f: impl FnMut(usize, usize)) {
        let s = self.st.num_actions();
        let range = |x: u32, f: &mut dyn FnMut(usize, usize)| {
            if x & (1 << 31) != 0 {
                let u = (x & !(1 << 31)) as usize;
                f(self.st.inst_lo[u] as usize, self.st.inst_lo[u + 1] as usize);
            } else {
                f(x as usize, x as usize + 2);
            }
        };
        if o < s {
            for &u in self.st.writes.get(o) {
                f(
                    self.st.inst_lo[u as usize] as usize,
                    self.st.inst_lo[u as usize + 1] as usize,
                );
            }
        } else {
            for &x in self.dclob.get(o - s) {
                range(x, &mut f);
            }
        }
    }
}

/// h^2 pair reachability by bit rows: `Some(true)` when a goal fact or pair
/// stays unreachable at the fixpoint, `Some(false)` once every goal pair is
/// reachable, `None` once `work` word operations are spent. A move applies
/// once every pair of its preconditions is reachable; it makes its effect
/// pairs reachable, and each effect with every fact reachable together with
/// all its preconditions and outside the ranges it writes.
/// Profiling counters (sweeps, moves processed, moves, facts, initial facts).
pub static PROF: [std::sync::atomic::AtomicU64; 5] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 5];

#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn h2(
    total: usize,
    ops: &Ops,
    init: &[u32],
    goals: &[u32],
    rows: &mut Vec<u64>,
    diag: &mut Vec<u64>,
    keep: &mut Vec<u64>,
    work: usize,
) -> Option<bool> {
    let words = total.div_ceil(64);
    let mut spent = total * words;
    if spent > work {
        return None;
    }
    rows.clear();
    rows.resize(total * words, 0);
    diag.clear();
    diag.resize(words, 0);
    keep.clear();
    keep.resize(words, 0);
    let get = |rows: &[u64], a: usize, b: usize| rows[a * words + b / 64] & (1 << (b % 64)) != 0;
    let set = |rows: &mut [u64], diag: &mut [u64], a: usize, b: usize| -> bool {
        let fresh = rows[a * words + b / 64] & (1 << (b % 64)) == 0;
        rows[a * words + b / 64] |= 1 << (b % 64);
        rows[b * words + a / 64] |= 1 << (a % 64);
        if a == b {
            diag[a / 64] |= 1 << (a % 64);
        }
        fresh
    };
    // Every pair of initial facts, a row at a time.
    for &a in init {
        keep[a as usize / 64] |= 1 << (a % 64);
    }
    for &a in init {
        for (r, k) in rows[a as usize * words..(a as usize + 1) * words]
            .iter_mut()
            .zip(keep.iter())
        {
            *r |= k;
        }
    }
    diag.copy_from_slice(keep);
    spent += init.len() * words;
    let goals_reached = |rows: &[u64]| {
        goals.iter().enumerate().all(|(i, &a)| {
            goals[i..]
                .iter()
                .all(|&b| get(rows, a as usize, b as usize))
        })
    };
    let n = ops.len();
    PROF[2].fetch_add(n as u64, std::sync::atomic::Ordering::Relaxed);
    PROF[3].fetch_add(total as u64, std::sync::atomic::Ordering::Relaxed);
    PROF[4].fetch_add(init.len() as u64, std::sync::atomic::Ordering::Relaxed);
    let mut applied = vec![false; n];
    let mut clock = 1u64;
    let mut stamp = vec![1u64; total];
    let mut diag_stamp = 1u64;
    let mut seen = vec![0u64; n];
    loop {
        PROF[0].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if goals_reached(rows) {
            return Some(false);
        }
        let mut changed = false;
        for o in 0..n {
            let (p1, p2) = ops.pre(o);
            spent += 1 + p1.len() + p2.len();
            let stale = if p1.is_empty() && p2.is_empty() {
                diag_stamp >= seen[o]
            } else {
                p1.iter().chain(p2).any(|&p| stamp[p as usize] >= seen[o])
            };
            if !stale {
                continue;
            }
            clock += 1;
            seen[o] = clock;
            PROF[1].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let eff = ops.eff(o);
            if !applied[o] {
                let ok = p1.iter().chain(p2).enumerate().all(|(i, &p)| {
                    p1.iter()
                        .chain(p2)
                        .skip(i)
                        .all(|&q| get(rows, p as usize, q as usize))
                });
                if !ok {
                    continue;
                }
                applied[o] = true;
                for (i, &a) in eff.iter().enumerate() {
                    for &b in &eff[i..] {
                        if set(rows, diag, a as usize, b as usize) {
                            changed = true;
                            stamp[a as usize] = clock;
                            stamp[b as usize] = clock;
                            if a == b {
                                diag_stamp = clock;
                            }
                        }
                    }
                }
            }
            // Facts that persist next to every effect.
            let mut first = true;
            for &p in p1.iter().chain(p2) {
                let row = &rows[p as usize * words..(p as usize + 1) * words];
                if first {
                    keep.copy_from_slice(row);
                    first = false;
                } else {
                    for (k, r) in keep.iter_mut().zip(row) {
                        *k &= r;
                    }
                }
            }
            if first {
                keep.copy_from_slice(diag);
            }
            ops.clobber(o, |lo, hi| {
                for f in lo..hi {
                    keep[f / 64] &= !(1 << (f % 64));
                }
            });
            spent += words * (p1.len() + p2.len() + eff.len() + 1);
            for &e in eff {
                let e = e as usize;
                for w in 0..words {
                    let new = keep[w] & !rows[e * words + w];
                    if new != 0 {
                        changed = true;
                        rows[e * words + w] |= new;
                        stamp[e] = clock;
                        let mut bits = new;
                        while bits != 0 {
                            let b = w * 64 + bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            rows[b * words + e / 64] |= 1 << (e % 64);
                            stamp[b] = clock;
                        }
                    }
                }
            }
            if spent > work {
                return None;
            }
        }
        if !changed {
            return Some(!goals_reached(rows));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindings::TypeContext;
    use crate::domain::Domain;
    use crate::lifted_fdr::plan::{refine_open, refine_threat, GlobalTypes};
    use crate::lifted_fdr::task::LiftedTask;
    use crate::problem::Problem;

    struct Rng(u64);

    impl Rng {
        fn next(&mut self, n: usize) -> usize {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((self.0 >> 33) as usize) % n
        }
    }

    /// A random STRIPS task over three objects: fluents `a/1`, `b/2`,
    /// `c/1`, a static `s/2`, four schemas of one to three parameters.
    /// Deletes are mostly of preconditions, so most tasks compile.
    fn random_task(r: &mut Rng) -> (String, String) {
        let vars = ["?x", "?y", "?z"];
        let objs = ["o0", "o1", "o2"];
        let atom = |r: &mut Rng, pred: usize, args: &[&str]| -> String {
            match pred {
                0 => format!("(a {})", args[r.next(args.len())]),
                1 => format!(
                    "(b {} {})",
                    args[r.next(args.len())],
                    args[r.next(args.len())]
                ),
                2 => format!("(c {})", args[r.next(args.len())]),
                _ => format!(
                    "(s {} {})",
                    args[r.next(args.len())],
                    args[r.next(args.len())]
                ),
            }
        };
        let mut domain =
            String::from("(define (domain rnd) (:requirements :strips :negative-preconditions)\n (:predicates (a ?x) (b ?x ?y) (c ?x) (s ?x ?y))\n");
        for k in 0..4 {
            let params = &vars[..1 + r.next(3)];
            let mut pre: Vec<String> = Vec::new();
            for _ in 0..1 + r.next(3) {
                let p = r.next(4);
                pre.push(atom(r, p, params));
            }
            if r.next(3) == 0 {
                let v = params[r.next(params.len())];
                if !pre.contains(&format!("(c {v})")) {
                    pre.push(format!("(not (c {v}))"));
                }
            }
            pre.sort();
            pre.dedup();
            let mut eff: Vec<String> = Vec::new();
            for _ in 0..1 + r.next(2) {
                let p = r.next(3);
                eff.push(atom(r, p, params));
            }
            for _ in 0..r.next(3) {
                let fluent: Vec<&String> = pre
                    .iter()
                    .filter(|a| !a.starts_with("(s ") && !a.starts_with("(not"))
                    .collect();
                if !fluent.is_empty() && r.next(4) != 0 {
                    eff.push(format!("(not {})", fluent[r.next(fluent.len())]));
                } else {
                    let p = r.next(3);
                    eff.push(format!("(not {})", atom(r, p, params)));
                }
            }
            eff.sort();
            eff.dedup();
            domain.push_str(&format!(
                " (:action act{k} :parameters ({}) :precondition (and {}) :effect (and {}))\n",
                params.join(" "),
                pre.join(" "),
                eff.join(" ")
            ));
        }
        domain.push(')');
        let mut init = Vec::new();
        for p in 0..4 {
            for &x in &objs {
                if p == 0 || p == 2 {
                    if r.next(3) == 0 {
                        init.push(format!("({} {x})", ["a", "b", "c"][p]));
                    }
                } else {
                    for &y in &objs {
                        if r.next(4) == 0 {
                            init.push(format!("({} {x} {y})", if p == 1 { "b" } else { "s" }));
                        }
                    }
                }
            }
        }
        let mut goal: Vec<String> = Vec::new();
        for _ in 0..1 + r.next(2) {
            let p = r.next(3);
            goal.push(atom(r, p, &objs));
        }
        goal.sort();
        goal.dedup();
        let problem = format!(
            "(define (problem p) (:domain rnd) (:objects o0 o1 o2)\n (:init {})\n (:goal (and {})))",
            init.join(" "),
            goal.join(" ")
        );
        (domain, problem)
    }

    /// Complete breadth-first search over the moves a check built: `Some`
    /// whether a state with every goal is reachable, `None` beyond `limit`
    /// states. A move sets its effects after clearing the ranges it writes.
    fn bfs(ops: &Ops, total: usize, init: &[u32], goals: &[u32], limit: usize) -> Option<bool> {
        let words = total.div_ceil(64);
        let mut start = vec![0u64; words];
        for &f in init {
            start[f as usize / 64] |= 1 << (f % 64);
        }
        let has = |s: &[u64], f: u32| s[f as usize / 64] & (1 << (f % 64)) != 0;
        let mut seen = std::collections::HashSet::new();
        seen.insert(start.clone());
        let mut queue = std::collections::VecDeque::from([start]);
        while let Some(state) = queue.pop_front() {
            if goals.iter().all(|&g| has(&state, g)) {
                return Some(true);
            }
            for o in 0..ops.len() {
                let (p1, p2) = ops.pre(o);
                if !p1.iter().chain(p2).all(|&p| has(&state, p)) {
                    continue;
                }
                let mut next = state.clone();
                ops.clobber(o, |lo, hi| {
                    for f in lo..hi {
                        next[f / 64] &= !(1 << (f % 64));
                    }
                });
                for &e in ops.eff(o) {
                    next[e as usize / 64] |= 1 << (e % 64);
                }
                if seen.insert(next.clone()) {
                    if seen.len() > limit {
                        return None;
                    }
                    queue.push_back(next);
                }
            }
        }
        Some(false)
    }

    #[derive(Default, Debug)]
    struct Tally {
        tasks: usize,
        plans: usize,
        unbound: usize,
        none_links: usize,
        dead: usize,
        bfs_unsolvable: usize,
        bfs_unknown: usize,
        dead_confirmed: usize,
        ancestors: usize,
        solutions: usize,
        multi: u64,
        choices: u64,
        dropped_steps: u64,
        dropped_links: u64,
    }

    /// On truncated refinement trees of random lifted tasks: a plan the test
    /// calls dead has no plan in a complete search over the same moves (the
    /// fixpoint is sound), and no ancestor of a validated complete plan is
    /// called dead, nor lacks such a plan (the encoding admits every real
    /// completion).
    fn property(positive: bool, small_caps: bool, seed: u64, cases: usize) -> Tally {
        let mut r = Rng(seed);
        let mut t = Tally::default();
        for _ in 0..cases {
            let (d, p) = random_task(&mut r);
            let (domain, problem): (Domain, Problem) = crate::lifted_fdr::tests::load(&d, &p);
            let Ok(task) = LiftedTask::compile(&domain, &problem) else {
                continue;
            };
            if task.unsolvable {
                continue;
            }
            let global = GlobalTypes(task.var_types.clone());
            let types = TypeContext {
                types: &domain.types,
                objects: &problem.objects,
                constants: &domain.constants,
                step_vars: &global,
            };
            let mut ctx = Ctx::new(&task, types);
            ctx.positive = positive;
            let ctx = ctx;
            let relaxed = Relaxed::build_with(&ctx, 100_000, true).unwrap();
            let mut dead = DeadH2::new(&ctx, &relaxed, Mode::Pop, usize::MAX);
            if small_caps {
                dead.copy_cap = 3;
                dead.choice_cap = 1;
            }
            t.tasks += 1;
            let Some(root) = Plan::initial(&ctx) else {
                continue;
            };
            // Per depth: (called dead, complete search over the moves).
            let mut path: Vec<(bool, Option<bool>)> = Vec::new();
            let mut stack = vec![(root, 0usize)];
            let mut seen = 0;
            while let Some((plan, depth)) = stack.pop() {
                seen += 1;
                if seen > 250 {
                    break;
                }
                path.truncate(depth);
                t.plans += 1;
                t.unbound += usize::from(plan.bindings.unbound_classes().next().is_some());
                t.none_links += crate::chain::iter(&plan.links)
                    .filter(|l| ctx.condition(&plan, l.consumer(), l.cond).value == LValue::None)
                    .count();
                let mut searched = None;
                let verdict = dead.check_with(
                    &ctx,
                    &plan,
                    usize::MAX,
                    Some(
                        &mut |ops: &Ops, total: usize, init: &[u32], goals: &[u32]| {
                            searched = bfs(ops, total, init, goals, 3_000);
                        },
                    ),
                );
                let called = verdict == Verdict::Dead;
                assert_ne!(verdict, Verdict::Over);
                t.dead += usize::from(called);
                t.bfs_unsolvable += usize::from(searched == Some(false));
                t.bfs_unknown += usize::from(searched.is_none());
                t.dead_confirmed += usize::from(called && searched == Some(false));
                if called {
                    assert_ne!(
                        searched,
                        Some(true),
                        "h^2 called a plan dead whose moves reach the goal\n{d}\n{p}"
                    );
                }
                path.push((called, searched));
                if plan.complete() {
                    if crate::lifted_fdr::search::complete(&ctx, &domain, &problem, &plan).is_some()
                    {
                        t.solutions += 1;
                        t.ancestors += path.len();
                        for (k, &(called, searched)) in path.iter().enumerate() {
                            assert!(
                                !called,
                                "an ancestor (depth {k}) of a valid plan was called dead\n{d}\n{p}"
                            );
                            assert_ne!(
                                searched,
                                Some(false),
                                "an ancestor (depth {k}) of a valid plan has no plan over its moves\n{d}\n{p}"
                            );
                        }
                    }
                    continue;
                }
                if plan.num_steps() > 4 {
                    continue;
                }
                let children = if let Some(threat) = crate::chain::iter(&plan.threats).next() {
                    refine_threat(&ctx, &plan, *threat, None)
                } else if let Some(open) = plan.opens.iter().next() {
                    refine_open(&ctx, &plan, *open, None)
                } else {
                    Vec::new()
                };
                for (_, child) in children {
                    stack.push((child, depth + 1));
                }
            }
            let c = &dead.counters;
            t.multi += c.multi.get();
            t.choices += c.choices.get();
            t.dropped_steps += c.dropped_steps.get();
            t.dropped_links += c.dropped_links.get();
        }
        eprintln!("lifted dead-h2 property (positive {positive}, small caps {small_caps}): {t:?}");
        t
    }

    #[test]
    fn lifted_dead_h2_is_sound_on_random_tasks() {
        for positive in [false, true] {
            let t = property(positive, false, 7 + u64::from(positive), 250);
            assert!(t.dead > 0 && t.solutions > 0 && t.ancestors > 0, "{t:?}");
            assert!(
                t.unbound > 0 && t.multi > 0 && t.choices > 0 && t.none_links > 0,
                "{t:?}"
            );
        }
    }

    #[test]
    fn lifted_dead_h2_fallbacks_are_sound() {
        for positive in [false, true] {
            let t = property(positive, true, 99 + u64::from(positive), 200);
            assert!(
                t.solutions > 0 && t.dropped_steps > 0 && t.dropped_links > 0,
                "{t:?}"
            );
        }
    }

    /// Search with the test at pop and at generation returns the same cost
    /// as blind search without it, and no false "no solution".
    #[test]
    fn search_with_lifted_dead_h2_keeps_optimal_costs() {
        use crate::lifted_fdr::search::{Config, Lane, Outcome};
        let mut r = Rng(2_027);
        let (mut solved, mut compared) = (0, 0);
        for _ in 0..150 {
            let (d, p) = random_task(&mut r);
            let (domain, problem) = crate::lifted_fdr::tests::load(&d, &p);
            let run = |dead_h2: Option<Mode>, lane: &str| {
                let config = Config {
                    lanes: vec![Lane::parse(lane).unwrap()],
                    node_limit: 5_000,
                    time_limit: Some(std::time::Duration::from_secs(2)),
                    dead_h2,
                    ..Config::default()
                };
                crate::lifted_fdr::solve(&domain, &problem, &config)
                    .ok()
                    .map(|(o, _)| o)
            };
            let Some(reference) = run(None, "ZLIFO@BLIND") else {
                continue;
            };
            let want = match reference {
                Outcome::Solved(s) => Some(s.cost),
                Outcome::NoSolution => None,
                Outcome::LimitReached => continue,
            };
            for mode in [Mode::Pop, Mode::Gen] {
                for lane in ["DEND-LC@TLMCUT", "ZLIFO@BLIND"] {
                    match run(Some(mode), lane) {
                        Some(Outcome::Solved(s)) => {
                            solved += 1;
                            assert_eq!(Some(s.cost), want, "{mode:?} {lane}\n{d}\n{p}");
                        }
                        Some(Outcome::NoSolution) => {
                            assert_eq!(want, None, "{mode:?} {lane}: false no-solution\n{d}\n{p}")
                        }
                        _ => {}
                    }
                    compared += 1;
                }
            }
        }
        eprintln!("lifted dead-h2 search test: {compared} runs compared, {solved} solved");
        assert!(solved > 50);
    }
}
