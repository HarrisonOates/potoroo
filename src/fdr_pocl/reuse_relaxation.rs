//! Reuse-aware additive values with reversible updates and ordered propagation.
//!
//! Only changed facts are restored between queries. Pending rules are bitsets
//! for the current and next pass, preserving the full scan's operator/effect
//! order and floating-point addition order while skipping unaffected rules.

use std::cell::RefMut;

use super::{sum_effort, AddEstimate, Fact, PartialPlan, Planner, RelaxedValues};

pub(super) enum Values<'a> {
    Base(&'a RelaxedValues),
    Reused(RefMut<'a, ReuseRelaxation>),
}

impl Values<'_> {
    pub(super) fn get(&self, fact: Fact) -> AddEstimate {
        match self {
            Self::Base(values) => AddEstimate {
                cost: values.cost[fact.variable][fact.value],
                work: values.work[fact.variable][fact.value],
            },
            Self::Reused(values) => values.get(fact),
        }
    }
}

trait Index: Copy {
    fn from_usize(value: usize) -> Self;
    fn index(self) -> usize;
}

impl Index for u32 {
    fn from_usize(value: usize) -> Self {
        u32::try_from(value).expect("compact workspace bounds checked before construction")
    }

    fn index(self) -> usize {
        self as usize
    }
}

impl Index for usize {
    fn from_usize(value: usize) -> Self {
        value
    }

    fn index(self) -> usize {
        self
    }
}

struct Rule<I> {
    requirements: I,
    effects: I,
    cost: f32,
}

/// Counts are conservative upper bounds: equal-requirement effect groups may
/// reduce the actual number of rules and requirement edges.
fn compact_count(mut counts: impl Iterator<Item = usize>) -> bool {
    counts
        .try_fold(0u32, |sum, count| {
            sum.checked_add(u32::try_from(count).ok()?)
        })
        .is_some()
}

pub(super) struct ReuseRelaxation {
    storage: Storage,
}

enum Storage {
    Compact(Workspace<u32>),
    Wide(Workspace<usize>),
}

impl ReuseRelaxation {
    pub(super) fn new(planner: &Planner<'_>) -> Self {
        let compact = compact_count(planner.base_relaxed.cost.iter().map(Vec::len))
            && compact_count(
                planner
                    .task
                    .operators
                    .iter()
                    .map(|op| op.effects.len())
                    .chain(planner.derived_supports.values().map(Vec::len)),
            )
            && compact_count(
                planner
                    .effect_requirements
                    .iter()
                    .flatten()
                    .map(|r| r.len())
                    .chain(planner.derived_supports.values().flatten().map(Vec::len)),
            );
        Self {
            storage: if compact {
                Storage::Compact(Workspace::new(planner))
            } else {
                Storage::Wide(Workspace::new(planner))
            },
        }
    }

    fn get(&self, fact: Fact) -> AddEstimate {
        match &self.storage {
            Storage::Compact(values) => values.values[values.encode(fact)],
            Storage::Wide(values) => values.values[values.encode(fact)],
        }
    }

    fn update(&mut self, planner: &Planner<'_>, plan: &PartialPlan) -> bool {
        match &mut self.storage {
            Storage::Compact(values) => values.update(planner, plan),
            Storage::Wide(values) => values.update(planner, plan),
        }
    }

    pub(super) fn evaluate(&mut self, planner: &Planner<'_>, plan: &PartialPlan) {
        self.update(planner, plan);
        #[cfg(test)]
        self.check_reference(planner, plan);
    }

    #[cfg(test)]
    fn check_reference(&self, planner: &Planner<'_>, plan: &PartialPlan) {
        match &self.storage {
            Storage::Compact(values) => values.check_reference(planner, plan),
            Storage::Wide(values) => values.check_reference(planner, plan),
        }
    }
}

struct Workspace<I> {
    offsets: Vec<usize>,
    values: Vec<AddEstimate>,
    /// Consecutive equal-requirement effects share a rule. A final sentinel
    /// supplies the end offsets; derived clauses retain the base scan's order.
    rules: Box<[Rule<I>]>,
    requirements: Box<[I]>,
    effects: Box<[I]>,
    /// Operator assignments occupy the first part of `effects` in SAS order.
    operator_ends: Box<[I]>,
    conditional: bool,
    /// Fact -> dependent rules, in a single adjacency allocation.
    dependency_ends: Vec<I>,
    dependencies: Vec<I>,
    current: Vec<u64>,
    next: Vec<u64>,
    has_next: bool,
    modified: Vec<u64>,
    undo: Vec<(usize, AddEstimate)>,
    /// Exact reusable-fact set for the retained values and the next query.
    /// Sibling refinements often change links or orderings without changing it.
    reused: Vec<u64>,
    query: Vec<u64>,
}

impl<I: Index> Workspace<I> {
    fn new(planner: &Planner<'_>) -> Self {
        let mut offsets = Vec::with_capacity(planner.task.variables.len());
        let facts = planner.base_relaxed.cost.iter().map(Vec::len).sum();
        let mut values = Vec::with_capacity(facts);
        for variable in 0..planner.task.variables.len() {
            offsets.push(values.len());
            values.extend(
                planner.base_relaxed.cost[variable]
                    .iter()
                    .zip(&planner.base_relaxed.work[variable])
                    .map(|(&cost, &work)| AddEstimate { cost, work }),
            );
        }
        let encode = |fact: Fact| I::from_usize(offsets[fact.variable] + fact.value);
        let mut rules = Vec::new();
        let mut requirements = Vec::new();
        let mut effects = Vec::new();
        let mut operator_ends = Vec::with_capacity(planner.task.operators.len() + 1);
        operator_ends.push(I::from_usize(0));
        for (operator, required) in planner.effect_requirements.iter().enumerate() {
            let action = &planner.task.operators[operator];
            for effect in 0..required.len() {
                if effect == 0 || !std::rc::Rc::ptr_eq(&required[effect - 1], &required[effect]) {
                    rules.push(Rule {
                        requirements: I::from_usize(requirements.len()),
                        effects: I::from_usize(effects.len()),
                        cost: planner.action_cost.resolve(action.cost) as f32,
                    });
                    requirements.extend(required[effect].iter().copied().map(encode));
                }
                effects.push(encode(action.effects[effect].assignment()));
            }
            operator_ends.push(I::from_usize(effects.len()));
        }
        for (&fact, clauses) in &planner.derived_supports {
            for clause in clauses {
                rules.push(Rule {
                    requirements: I::from_usize(requirements.len()),
                    effects: I::from_usize(effects.len()),
                    cost: 0.0,
                });
                requirements.extend(clause.iter().copied().map(encode));
                effects.push(encode(fact));
            }
        }
        let rule_count = rules.len();
        rules.push(Rule {
            requirements: I::from_usize(requirements.len()),
            effects: I::from_usize(effects.len()),
            cost: 0.0,
        });
        let mut result = Self {
            offsets,
            values,
            rules: rules.into_boxed_slice(),
            requirements: requirements.into_boxed_slice(),
            effects: effects.into_boxed_slice(),
            operator_ends: operator_ends.into_boxed_slice(),
            conditional: planner.task.operators.iter().any(|op| {
                op.effects
                    .iter()
                    .any(|effect| !effect.conditions.is_empty())
            }),
            dependency_ends: vec![I::from_usize(0); facts + 1],
            dependencies: Vec::new(),
            current: vec![0; rule_count.div_ceil(64)],
            next: vec![0; rule_count.div_ceil(64)],
            has_next: false,
            modified: vec![0; facts.div_ceil(64)],
            undo: Vec::new(),
            reused: vec![0; facts.div_ceil(64)],
            query: vec![0; facts.div_ceil(64)],
        };
        for &index in &result.requirements {
            let end = &mut result.dependency_ends[index.index() + 1];
            *end = I::from_usize(end.index() + 1);
        }
        for index in 1..result.dependency_ends.len() {
            result.dependency_ends[index] = I::from_usize(
                result.dependency_ends[index].index() + result.dependency_ends[index - 1].index(),
            );
        }
        result
            .dependencies
            .resize(result.dependency_ends[facts].index(), I::from_usize(0));
        let mut cursors = result.dependency_ends[..facts]
            .iter()
            .map(|&i| i.index())
            .collect::<Vec<_>>();
        for rule in 0..rule_count {
            for &index in &result.requirements[result.rules[rule].requirements.index()
                ..result.rules[rule + 1].requirements.index()]
            {
                result.dependencies[cursors[index.index()]] = I::from_usize(rule);
                cursors[index.index()] += 1;
            }
        }
        result
    }

    fn encode(&self, fact: Fact) -> usize {
        self.offsets[fact.variable] + fact.value
    }

    fn set_index(&mut self, index: usize, value: AddEstimate, cursor: usize) {
        let previous = self.values[index];
        if previous.cost == value.cost && previous.work == value.work {
            return;
        }
        let bit = 1u64 << (index % 64);
        if self.modified[index / 64] & bit == 0 {
            self.modified[index / 64] |= bit;
            self.undo.push((index, previous));
        }
        self.values[index] = value;
        for &rule in &self.dependencies
            [self.dependency_ends[index].index()..self.dependency_ends[index + 1].index()]
        {
            let rule = rule.index();
            let pending = if rule >= cursor {
                &mut self.current
            } else {
                self.has_next = true;
                &mut self.next
            };
            pending[rule / 64] |= 1u64 << (rule % 64);
        }
    }

    fn improve(&mut self, index: usize, value: AddEstimate, cursor: usize) {
        let previous = self.values[index];
        if value.cost < previous.cost || (value.cost == previous.cost && value.work < previous.work)
        {
            self.set_index(index, value, cursor);
        }
    }

    fn update(&mut self, planner: &Planner<'_>, plan: &PartialPlan) -> bool {
        self.query.fill(0);
        if !self.conditional && plan.suppressed.is_empty() {
            // Ordinary STRIPS queries can read the encoded assignments directly.
            // Conditional or explicitly suppressed effects keep the exact guard
            // checks, including commitments introduced by later refinements.
            for step in plan.steps() {
                for &fact in &self.effects[self.operator_ends[step.operator].index()
                    ..self.operator_ends[step.operator + 1].index()]
                {
                    let fact = fact.index();
                    self.query[fact / 64] |= 1u64 << (fact % 64);
                }
            }
        } else {
            for step in plan.steps() {
                for (index, effect) in planner.task.operators[step.operator]
                    .effects
                    .iter()
                    .enumerate()
                {
                    if !plan.effect_cannot_fire(planner.task, step, index) {
                        let fact = self.encode(effect.assignment());
                        self.query[fact / 64] |= 1u64 << (fact % 64);
                    }
                }
            }
        }
        if self.query == self.reused {
            return true;
        }
        std::mem::swap(&mut self.query, &mut self.reused);
        while let Some((index, previous)) = self.undo.pop() {
            self.values[index] = previous;
            self.modified[index / 64] &= !(1u64 << (index % 64));
        }
        for word in 0..self.reused.len() {
            let mut facts = self.reused[word];
            while facts != 0 {
                let index = word * 64 + facts.trailing_zeros() as usize;
                facts &= facts - 1;
                // Reusing an effect still requires a causal link.
                self.set_index(index, AddEstimate { cost: 0.0, work: 1 }, 0);
            }
        }
        loop {
            for word in 0..self.current.len() {
                while self.current[word] != 0 {
                    let rule = word * 64 + self.current[word].trailing_zeros() as usize;
                    self.current[word] &= self.current[word] - 1;
                    let entry = &self.rules[rule];
                    let end = &self.rules[rule + 1];
                    let effect_range = entry.effects.index()..end.effects.index();
                    let mut value = AddEstimate {
                        cost: entry.cost,
                        work: 1,
                    };
                    for &fact in
                        &self.requirements[entry.requirements.index()..end.requirements.index()]
                    {
                        let required = self.values[fact.index()];
                        value.cost += required.cost;
                        value.work = sum_effort(value.work, required.work);
                    }
                    if !value.cost.is_finite() {
                        continue;
                    }
                    // Equal-requirement effects cannot improve their own
                    // requirements: costs are nonnegative and effort positive.
                    for effect in effect_range {
                        self.improve(self.effects[effect].index(), value, rule + 1);
                    }
                }
            }
            if !self.has_next {
                break;
            }
            self.has_next = false;
            std::mem::swap(&mut self.current, &mut self.next);
        }
        false
    }

    #[cfg(test)]
    fn check_reference(&self, planner: &Planner<'_>, plan: &PartialPlan) {
        let mut expected = planner.base_relaxed.clone();
        for step in plan.steps() {
            for (index, effect) in planner.task.operators[step.operator]
                .effects
                .iter()
                .enumerate()
            {
                if !plan.effect_cannot_fire(planner.task, step, index) {
                    expected.cost[effect.variable][effect.post] = 0.0;
                    expected.work[effect.variable][effect.post] = 1;
                }
            }
        }
        super::saturate_relaxed_values(
            planner.task,
            &planner.effect_requirements,
            &planner.derived_supports,
            &mut expected,
            planner.action_cost,
        );
        for (variable, values) in planner.task.variables.iter().enumerate() {
            for value in 0..values.values.len() {
                let actual = self.values[self.encode(Fact::new(variable, value))];
                assert_eq!(
                    actual.cost.to_bits(),
                    expected.cost[variable][value].to_bits(),
                    "cost at {variable}={value}"
                );
                assert_eq!(
                    actual.work, expected.work[variable][value],
                    "effort at {variable}={value}"
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{OpenCondition, Step};
    use super::*;
    use crate::fdr::{Axiom, Effect, Operator, Task, Variable};
    use crate::params::ActionCost;

    #[test]
    fn compact_bounds_include_cumulative_offsets() {
        assert!(compact_count([0, u32::MAX as usize].into_iter()));
        assert!(!compact_count([u32::MAX as usize, 1].into_iter()));
        #[cfg(target_pointer_width = "64")]
        assert!(!compact_count([u32::MAX as usize + 1].into_iter()));
    }

    #[test]
    fn cached_values_follow_effect_eligibility_not_step_identity() {
        let effect = |variable, conditions| Effect {
            conditions,
            variable,
            pre: None,
            post: 1,
        };
        let task = Task {
            variables: (0..3)
                .map(|index| Variable {
                    name: format!("v{index}"),
                    values: vec!["off".into(), "on".into()],
                })
                .collect(),
            initial: vec![0; 3],
            goals: vec![Fact::new(1, 1)],
            operators: vec![
                Operator {
                    name: "guarded".into(),
                    prevail: Vec::new(),
                    cost: 1,
                    effects: vec![effect(1, vec![Fact::new(0, 1)]), effect(2, Vec::new())],
                },
                Operator {
                    name: "unconditional".into(),
                    prevail: Vec::new(),
                    cost: 2,
                    effects: vec![effect(2, Vec::new()), effect(1, Vec::new())],
                },
                Operator {
                    name: "guard".into(),
                    prevail: Vec::new(),
                    cost: 1,
                    effects: vec![effect(0, Vec::new())],
                },
            ],
            mutex_groups: Vec::new(),
            axioms: Vec::new(),
        };
        let planner = Planner::new(&task);
        let initial = PartialPlan::initial(&task);
        let mut guarded = initial.clone();
        guarded.push_step(Step { id: 1, operator: 0 });
        let mut same_facts = initial.clone();
        same_facts.push_step(Step { id: 1, operator: 1 });
        same_facts.push_step(Step { id: 2, operator: 1 });
        let mut suppressed = guarded.clone();
        suppressed.suppress_effect(1, 0);
        let mut contradicted = guarded.clone();
        contradicted.push_open(OpenCondition {
            consumer: 1,
            condition: Fact::new(0, 0),
        });
        let mut different_facts = initial.clone();
        different_facts.push_step(Step { id: 1, operator: 2 });
        let mut workspace = ReuseRelaxation::new(&planner);
        for (plan, hit) in [
            (&initial, true),
            (&guarded, false),
            (&same_facts, true),
            (&suppressed, false),
            (&contradicted, true),
            (&guarded, false),
            (&different_facts, false),
            (&initial, false),
            (&initial, true),
        ] {
            assert_eq!(workspace.update(&planner, plan), hit);
            workspace.check_reference(&planner, plan);
        }
    }

    #[test]
    fn warmed_updates_restore_only_changed_facts_without_allocating() {
        let count = 128;
        let task = Task {
            variables: (0..count)
                .map(|index| Variable {
                    name: format!("v{index}"),
                    values: vec!["off".into(), "on".into()],
                })
                .collect(),
            initial: vec![0; count],
            goals: vec![Fact::new(count - 1, 1)],
            operators: (0..count)
                .map(|index| Operator {
                    name: format!("op{index}"),
                    prevail: if index == 0 {
                        Vec::new()
                    } else {
                        vec![Fact::new(index - 1, 1)]
                    },
                    effects: vec![Effect {
                        conditions: Vec::new(),
                        variable: index,
                        pre: None,
                        post: 1,
                    }],
                    cost: 1,
                })
                .collect(),
            mutex_groups: Vec::new(),
            axioms: Vec::new(),
        };
        let planner = Planner::new(&task);
        let initial = PartialPlan::initial(&task);
        let mut reused = initial.clone();
        reused.push_step(Step { id: 1, operator: 0 });
        let mut workspace = Workspace::<u32>::new(&planner);
        workspace.update(&planner, &reused);
        assert_eq!(workspace.undo.len(), count);
        for plan in [&initial, &reused, &reused, &initial] {
            let (_, allocations) =
                crate::alloc_test::allocations_during(|| workspace.update(&planner, plan));
            assert_eq!(allocations, 0);
            workspace.check_reference(&planner, plan);
            assert!(workspace
                .current
                .iter()
                .chain(&workspace.next)
                .all(|&bits| bits == 0));
        }
        assert!(workspace.undo.is_empty());
        // Distinguish facts on both sides of bitset word boundaries.
        for operator in [0, 31, 32, 63, 64, 127] {
            let mut plan = initial.clone();
            plan.push_step(Step { id: 1, operator });
            assert!(!workspace.update(&planner, &plan));
            workspace.check_reference(&planner, &plan);
            assert!(workspace.update(&planner, &plan));
        }
        // Even an explicitly suppressed unconditional effect must be excluded
        // when a caller constructs a plan with that restriction.
        let mut suppressed = reused.clone();
        suppressed.suppress_effect(1, 0);
        workspace.update(&planner, &suppressed);
        workspace.check_reference(&planner, &suppressed);
        assert!(workspace.update(&planner, &initial));
    }

    #[test]
    fn incremental_queries_match_full_scans_with_guards_axioms_cycles_and_cost_ties() {
        let mut random = 17u64;
        let mut draw = |max: usize| {
            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
            ((random >> 32) as usize) % max
        };
        for case in 0..48 {
            let mut task = Task {
                variables: (0..14)
                    .map(|v| Variable {
                        name: format!("v{v}"),
                        values: (0..2 + v % 2).map(|n| n.to_string()).collect(),
                    })
                    .collect(),
                initial: vec![0; 14],
                goals: vec![Fact::new(10, 1)],
                operators: Vec::new(),
                mutex_groups: Vec::new(),
                axioms: vec![Axiom {
                    conditions: vec![Fact::new(1, 1), Fact::new(4, 1)],
                    variable: 11,
                    pre: 0,
                    post: 1,
                }],
            };
            for operator in 0..28 {
                let prevail = (0..if operator < 3 { 0 } else { 2 })
                    .map(|_| Fact::new(draw(13), draw(2)))
                    .collect();
                let first = draw(11);
                let effects = (0..1 + operator % 3)
                    .map(|index| Effect {
                        conditions: if operator % 4 == 0 && index == 1 {
                            vec![Fact::new(draw(13), draw(2))]
                        } else {
                            Vec::new()
                        },
                        variable: (first + index) % 11,
                        pre: None,
                        post: draw(2),
                    })
                    .collect();
                task.operators.push(Operator {
                    name: format!("op{operator}"),
                    prevail,
                    effects,
                    cost: [0, 1, 3, 1 << 24, (1 << 24) + 1][draw(5)],
                });
            }
            for action_cost in [ActionCost::Task, ActionCost::Unit] {
                let planner = Planner::with_action_cost(&task, action_cost);
                assert!(planner.reuse_relaxed.get().is_none());
                let initial = PartialPlan::initial(&task);
                let _ = planner.open_estimate(&initial, false);
                assert!(planner.reuse_relaxed.get().is_none());
                let mut wide = Workspace::<usize>::new(&planner);
                for query in 0..24 {
                    let mut plan = initial.clone();
                    for id in 1..=query % 7 {
                        let operator = draw(task.operators.len());
                        plan.push_step(Step { id, operator });
                        if (case + query) % 3 == 0 {
                            plan.suppress_effect(id, 0);
                        }
                        if let Some(guard) = task.operators[operator]
                            .effects
                            .iter()
                            .flat_map(|effect| &effect.conditions)
                            .next()
                        {
                            plan.push_open(OpenCondition {
                                consumer: id,
                                condition: Fact::new(guard.variable, 1 - guard.value),
                            });
                        }
                    }
                    // Every evaluation checks every fact against the old full
                    // scan, including unrelated plans and a reset to the base.
                    let _ = planner.open_estimate(&plan, true);
                    let _ = planner.open_estimate(&initial, true);
                    for query in [&plan, &initial] {
                        wide.update(&planner, query);
                        wide.check_reference(&planner, query);
                    }
                }
            }
        }
    }
}
