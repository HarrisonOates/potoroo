//! The static atom table: weighted delete-relaxed reachability of ground
//! atoms from the initial state, over the lifted schemas.
//!
//! Costs are schema costs times [`SCALE`]. Each reached ground atom carries
//! its h^max and h^add cost from the initial state; each schema records
//! whether some ground instance is relaxed-reachable. Only ground atoms are
//! stored, and action instances are never enumerated: each schema rule is
//! evaluated as a chain of binary joins over intermediate relations that
//! keep only the variables still needed (Powerlifted's h^max Datalog
//! decomposition), so the work per round scales with the intermediate
//! relations, not with the ground actions. Statics, initial facts, `none`
//! facts and the overridden-`none` rule follow `Relaxed::build_with`, so the
//! h^max values equal the ground LM-cut task's.

use std::borrow::Cow;

use crate::fasthash::{FastMap, FastSet};
use crate::predicates::Predicate;
use crate::terms::{Object, Term};

use super::binds::Resolved;
use super::lterm::{LAtom, LTerm, Scope};
use super::objset::ObjSet;
use super::plan::{Ctx, Plan, GOAL_ID};
#[cfg(test)]
use super::relaxed::make_joins;
use super::relaxed::{ground_fact, object, BuildError, GroundFact, Rel, RelKey, SCALE};
use super::task::{LFact, LSchema, LValue};

/// One reachable atom's costs and objects.
struct Atom {
    fact: GroundFact,
    hmax: u32,
    hadd: u32,
}

/// Each schema's cost times [`SCALE`].
fn scaled_costs(ctx: &Ctx) -> Result<Vec<u32>, BuildError> {
    ctx.task
        .schemas
        .iter()
        .map(|s| {
            u32::try_from(s.cost)
                .ok()
                .and_then(|c| c.checked_mul(SCALE))
                .ok_or(BuildError::CostRange)
        })
        .collect()
}

/// A schema-local variable: global variable minus the schema's base.
type Slot = u16;

/// Costs of a partial binding, aggregated over the bindings a row stands
/// for: the least h^max and h^add (each precondition counted once, in the
/// one leaf or filter that reads it) and the greatest h^max (so a cost
/// overflow anywhere among the applicable instances is still reported).
#[derive(Clone, Copy)]
struct Cost {
    max: u32,
    add: u32,
    top: u32,
}

impl Cost {
    const FREE: Cost = Cost {
        max: 0,
        add: 0,
        top: 0,
    };

    fn of(max: u32, add: u32) -> Cost {
        Cost { max, add, top: max }
    }

    /// Both parts of one binding.
    fn and(self, o: Cost) -> Cost {
        Cost {
            max: self.max.max(o.max),
            add: self.add.saturating_add(o.add),
            top: self.top.max(o.top),
        }
    }

    /// Either of two bindings (a projected-out value).
    fn or(&mut self, o: Cost) {
        self.max = self.max.min(o.max);
        self.add = self.add.min(o.add);
        self.top = self.top.max(o.top);
    }
}

/// An intermediate relation over schema variables: distinct rows of
/// `vars.len()` objects, flattened, each with its costs.
#[derive(Clone)]
struct VRel {
    vars: Vec<Slot>,
    rows: Vec<Object>,
    costs: Vec<Cost>,
}

impl VRel {
    fn len(&self) -> usize {
        self.costs.len()
    }

    fn row(&self, i: usize) -> &[Object] {
        let k = self.vars.len();
        &self.rows[i * k..(i + 1) * k]
    }

    fn iter(&self) -> impl Iterator<Item = (&[Object], Cost)> + '_ {
        (0..self.len()).map(|i| (self.row(i), self.costs[i]))
    }
}

/// Builds a [`VRel`], merging rows that agree on its variables.
struct Acc {
    ids: FastMap<Vec<Object>, u32>,
    key: Vec<Object>,
    rel: VRel,
}

impl Acc {
    fn new(vars: Vec<Slot>) -> Acc {
        Acc {
            ids: Default::default(),
            key: Vec::with_capacity(vars.len()),
            rel: VRel {
                vars,
                rows: Vec::new(),
                costs: Vec::new(),
            },
        }
    }

    fn add(&mut self, binding: &[Option<Object>], cost: Cost) {
        self.key.clear();
        self.key.extend(
            self.rel
                .vars
                .iter()
                .map(|&v| binding[v as usize].expect("bound")),
        );
        match self.ids.get(self.key.as_slice()) {
            Some(&i) => self.rel.costs[i as usize].or(cost),
            None => {
                self.ids
                    .insert(self.key.clone(), self.rel.costs.len() as u32);
                self.rel.rows.extend_from_slice(&self.key);
                self.rel.costs.push(cost);
            }
        }
    }
}

/// The shortest posting list `list` gives for the constants of `terms`;
/// `None` when they have none.
fn shortest<'x>(terms: &[Term], list: impl Fn(usize, Object) -> &'x [u32]) -> Option<&'x [u32]> {
    let mut best: Option<&[u32]> = None;
    for (i, term) in terms.iter().enumerate() {
        if let Term::Object(o) = term {
            let l = list(i, *o);
            if best.is_none_or(|b| l.len() < b.len()) {
                best = Some(l);
            }
        }
    }
    best
}

/// Where a leaf's rows come from.
enum Source {
    Static(Predicate),
    /// The reached atoms of a variable's value part.
    Fluent(u32, u16),
    /// The objects of the (one) variable's type.
    Type,
}

/// A positive literal of a rule body, or the type of a variable no literal
/// binds.
struct Leaf {
    source: Source,
    terms: Vec<Term>,
    /// The distinct variables of `terms`.
    vars: Vec<Slot>,
}

/// A test on bound variables, applied once when all its variables are.
enum Check<'a> {
    Eq(Term, Term),
    Ne(Term, Term),
    NotStatic(&'a crate::formula::Atom),
    /// A `none` condition: true at cost 0 for an unvalued instance, at the
    /// atom's cost once reached, false otherwise.
    None(&'a LFact),
}

struct Filter<'a> {
    vars: Vec<Slot>,
    check: Check<'a>,
}

/// What a rule derives from a head row.
enum Out {
    /// The `none` condition `conditions[i]` (interned when unvalued).
    Cond(usize),
    /// The assignment `assigns[i]`, unless overridden.
    Write(usize),
}

/// Outputs over one variable set: the rule body is projected onto `vars`.
struct Head {
    vars: Vec<Slot>,
    outs: Vec<Out>,
}

/// A schema as a Datalog rule.
struct Rule<'a> {
    schema: &'a LSchema,
    leaves: Vec<Leaf>,
    filters: Vec<Filter<'a>>,
    heads: Vec<Head>,
    /// Per assignment: the value assignments of the same variable, which
    /// override it on the same instance when it assigns `none`.
    overriders: Vec<Vec<usize>>,
    types: Vec<ObjSet>,
}

impl<'a> Rule<'a> {
    fn new(ctx: &Ctx, schema: &'a LSchema) -> Rule<'a> {
        let base = schema.var_base;
        let slots = |terms: &mut dyn Iterator<Item = &Term>| -> Vec<Slot> {
            let mut out: Vec<Slot> = Vec::new();
            for t in terms {
                if let Term::Variable(v) = t {
                    let s = (v.0 - base) as Slot;
                    if !out.contains(&s) {
                        out.push(s);
                    }
                }
            }
            out
        };
        let mut leaves: Vec<Leaf> = Vec::new();
        for a in &schema.statics {
            leaves.push(Leaf {
                source: Source::Static(a.predicate),
                vars: slots(&mut a.terms.iter()),
                terms: a.terms.clone(),
            });
        }
        let mut filters: Vec<Filter> = Vec::new();
        for (i, c) in schema.conditions.iter().enumerate() {
            match &c.value {
                LValue::Part { part, args } => {
                    let terms: Vec<Term> = c.inv.iter().chain(args).copied().collect();
                    leaves.push(Leaf {
                        source: Source::Fluent(c.var, *part),
                        vars: slots(&mut terms.iter()),
                        terms,
                    });
                }
                LValue::None => filters.push(Filter {
                    vars: slots(&mut c.inv.iter()),
                    check: Check::None(&schema.conditions[i]),
                }),
            }
        }
        for v in 0..schema.var_count {
            let s = v as Slot;
            if !leaves.iter().any(|l| l.vars.contains(&s)) {
                leaves.push(Leaf {
                    source: Source::Type,
                    terms: vec![Term::Variable(crate::terms::Variable(base + v))],
                    vars: vec![s],
                });
            }
        }
        for (l, r) in &schema.equalities {
            filters.push(Filter {
                vars: slots(&mut [l, r].into_iter()),
                check: Check::Eq(*l, *r),
            });
        }
        for (l, r) in &schema.inequalities {
            filters.push(Filter {
                vars: slots(&mut [l, r].into_iter()),
                check: Check::Ne(*l, *r),
            });
        }
        for a in &schema.negated_statics {
            filters.push(Filter {
                vars: slots(&mut a.terms.iter()),
                check: Check::NotStatic(a),
            });
        }
        let overriders: Vec<Vec<usize>> = schema
            .assigns
            .iter()
            .map(|w| match w.fact.value {
                LValue::None => (0..schema.assigns.len())
                    .filter(|&j| {
                        let o = &schema.assigns[j].fact;
                        !matches!(o.value, LValue::None)
                            && o.var == w.fact.var
                            && o.inv.len() == w.fact.inv.len()
                    })
                    .collect(),
                LValue::Part { .. } => Vec::new(),
            })
            .collect();
        let mut heads: Vec<Head> = Vec::new();
        let mut put = |mut vars: Vec<Slot>, out: Out| {
            vars.sort_unstable();
            vars.dedup();
            match heads.iter_mut().find(|h| h.vars == vars) {
                Some(h) => h.outs.push(out),
                None => heads.push(Head {
                    vars,
                    outs: vec![out],
                }),
            }
        };
        for (i, c) in schema.conditions.iter().enumerate() {
            if matches!(c.value, LValue::None) {
                put(slots(&mut c.inv.iter()), Out::Cond(i));
            }
        }
        for (i, w) in schema.assigns.iter().enumerate() {
            let args: &[Term] = match &w.fact.value {
                LValue::None => &[],
                LValue::Part { args, .. } => args,
            };
            let mut vars = slots(&mut w.fact.inv.iter().chain(args));
            // The overriding assignments' instances decide the override.
            for &j in &overriders[i] {
                vars.extend(slots(&mut schema.assigns[j].fact.inv.iter()));
            }
            put(vars, Out::Write(i));
        }
        if heads.is_empty() {
            // Nothing derived: the empty head still records liveness.
            heads.push(Head {
                vars: Vec::new(),
                outs: Vec::new(),
            });
        }
        let types = (0..schema.var_count)
            .map(|i| ctx.type_set(crate::terms::Variable(base + i)))
            .collect();
        Rule {
            schema,
            leaves,
            filters,
            heads,
            overriders,
            types,
        }
    }
}

/// One evaluation of a rule body for one head.
struct Eval<'a, 'r> {
    table: &'a AtomTable,
    ctx: &'a Ctx<'a>,
    rule: &'r Rule<'r>,
    binding: Vec<Option<Object>>,
    /// Filters already applied (each exactly once).
    applied: Vec<bool>,
    /// Per variable, the relations (built or still to build) over it.
    uses: Vec<u32>,
    in_head: Vec<bool>,
}

impl Eval<'_, '_> {
    /// Marks the unapplied filters over `vars` applied and returns them.
    fn take_filters(&mut self, vars: &[Slot]) -> Vec<usize> {
        let mut now = Vec::new();
        for (i, f) in self.rule.filters.iter().enumerate() {
            if !self.applied[i] && f.vars.iter().all(|v| vars.contains(v)) {
                self.applied[i] = true;
                now.push(i);
            }
        }
        now
    }

    /// The variables of a new relation over `vars` that something else
    /// still needs; the relations it replaces are already uncounted.
    fn kept(&mut self, vars: &[Slot]) -> Vec<Slot> {
        let filters = &self.rule.filters;
        let applied = &self.applied;
        let kept: Vec<Slot> = vars
            .iter()
            .copied()
            .filter(|&v| {
                self.in_head[v as usize]
                    || self.uses[v as usize] > 0
                    || filters
                        .iter()
                        .enumerate()
                        .any(|(i, f)| !applied[i] && f.vars.contains(&v))
            })
            .collect();
        for &v in &kept {
            self.uses[v as usize] += 1;
        }
        kept
    }

    /// The current binding's cost through `filters`; `None` when one fails.
    fn check(&self, filters: &[usize], cost: Cost) -> Option<Cost> {
        let base = self.rule.schema.var_base;
        let b = &self.binding;
        let mut cost = cost;
        for &i in filters {
            match self.rule.filters[i].check {
                Check::Eq(l, r) => {
                    if object(l, base, b) != object(r, base, b) {
                        return None;
                    }
                }
                Check::Ne(l, r) => {
                    if object(l, base, b) == object(r, base, b) {
                        return None;
                    }
                }
                Check::NotStatic(a) => {
                    let ground = crate::formula::Atom {
                        predicate: a.predicate,
                        terms: a
                            .terms
                            .iter()
                            .map(|t| Term::Object(object(*t, base, b).expect("bound")))
                            .collect(),
                    };
                    if self.ctx.task.static_atoms.contains(&ground) {
                        return None;
                    }
                }
                Check::None(c) => {
                    let fact = ground_fact(c, base, b);
                    let t = self.table;
                    let c = match t.ids.get(&fact) {
                        Some(&id) => Cost::of(t.atoms[id].hmax, t.atoms[id].hadd),
                        None if t.always(&fact) => Cost::FREE,
                        // A `none` not produced yet.
                        None => return None,
                    };
                    cost = cost.and(c);
                }
            }
        }
        Some(cost)
    }

    /// The one-row relation over no variables, through the variable-free
    /// filters.
    fn unit(&mut self) -> VRel {
        let now = self.take_filters(&[]);
        let mut acc = Acc::new(Vec::new());
        if let Some(c) = self.check(&now, Cost::FREE) {
            acc.add(&self.binding, c);
        }
        acc.rel
    }

    fn leaf(&mut self, leaf: &Leaf) -> VRel {
        for &v in &leaf.vars {
            self.uses[v as usize] -= 1;
        }
        let now = self.take_filters(&leaf.vars);
        let mut acc = Acc::new(self.kept(&leaf.vars));
        let base = self.rule.schema.var_base;
        let t = self.table;
        let mut row: Vec<Object> = Vec::new();
        let mut each = |ev: &mut Self, row: &[Object], cost: Cost| {
            let mut ok = row.len() == leaf.terms.len();
            for (term, &o) in leaf.terms.iter().zip(row) {
                ok = match *term {
                    Term::Object(c) => c == o,
                    Term::Variable(v) => {
                        let s = (v.0 - base) as usize;
                        match ev.binding[s] {
                            Some(b) => b == o,
                            None if ev.rule.types[s].contains(o) => {
                                ev.binding[s] = Some(o);
                                true
                            }
                            None => false,
                        }
                    }
                };
                if !ok {
                    break;
                }
            }
            if ok {
                if let Some(c) = ev.check(&now, cost) {
                    acc.add(&ev.binding, c);
                }
            }
            for &v in &leaf.vars {
                ev.binding[v as usize] = None;
            }
        };
        match leaf.source {
            Source::Static(p) => {
                if let Some(table) = self.ctx.static_tables.get(&p) {
                    match shortest(&leaf.terms, |i, o| table.with(i, o)) {
                        Some(ids) => ids
                            .iter()
                            .for_each(|&r| each(self, &table.rows[r as usize], Cost::FREE)),
                        None => table.rows.iter().for_each(|r| each(self, r, Cost::FREE)),
                    }
                }
            }
            Source::Fluent(var, part) => {
                let all = t
                    .by_part
                    .get(&(var, Some(part)))
                    .map_or(&[][..], |v| v.as_slice());
                let ids = shortest(&leaf.terms, |i, o| {
                    t.by_slot
                        .get(&(var, Some(part), i as u8, o))
                        .map_or(&[][..], |v| v.as_slice())
                });
                for &id in ids.unwrap_or(all) {
                    let atom = &t.atoms[id as usize];
                    row.clear();
                    row.extend(objects_of(&atom.fact).copied());
                    each(self, &row, Cost::of(atom.hmax, atom.hadd));
                }
            }
            Source::Type => {
                let s = leaf.vars[0] as usize;
                let objects: Vec<Object> = self.rule.types[s].iter().collect();
                for o in objects {
                    each(self, &[o], Cost::FREE);
                }
            }
        }
        acc.rel
    }

    /// `a` joined with `b` on their shared variables, through the filters
    /// they now cover, projected onto the variables still needed.
    fn join(&mut self, a: &VRel, b: &VRel) -> VRel {
        for &v in a.vars.iter().chain(&b.vars) {
            self.uses[v as usize] -= 1;
        }
        let mut vars = a.vars.clone();
        vars.extend(b.vars.iter().copied().filter(|v| !a.vars.contains(v)));
        let now = self.take_filters(&vars);
        let mut acc = Acc::new(self.kept(&vars));
        // Index the smaller relation on the shared variables.
        let (small, large) = if a.len() <= b.len() { (a, b) } else { (b, a) };
        let shared: Vec<(usize, usize)> = small
            .vars
            .iter()
            .enumerate()
            .filter_map(|(i, v)| large.vars.iter().position(|w| w == v).map(|j| (i, j)))
            .collect();
        let mut index: FastMap<Vec<Object>, Vec<u32>> = Default::default();
        for i in 0..small.len() {
            let row = small.row(i);
            index
                .entry(shared.iter().map(|&(s, _)| row[s]).collect())
                .or_default()
                .push(i as u32);
        }
        let mut key: Vec<Object> = Vec::with_capacity(shared.len());
        for (row, cost) in large.iter() {
            key.clear();
            key.extend(shared.iter().map(|&(_, l)| row[l]));
            let Some(partners) = index.get(key.as_slice()) else {
                continue;
            };
            for (&v, &o) in large.vars.iter().zip(row) {
                self.binding[v as usize] = Some(o);
            }
            for &i in partners {
                for (&v, &o) in small.vars.iter().zip(small.row(i as usize)) {
                    self.binding[v as usize] = Some(o);
                }
                if let Some(c) = self.check(&now, cost.and(small.costs[i as usize])) {
                    acc.add(&self.binding, c);
                }
            }
            for &v in &vars {
                self.binding[v as usize] = None;
            }
        }
        acc.rel
    }
}

pub struct AtomTable {
    atoms: Vec<Atom>,
    ids: FastMap<GroundFact, usize>,
    /// Instances with an initial value (variable, instance objects).
    valued: FastSet<(u32, Vec<Object>)>,
    live: Vec<bool>,
    by_part: FastMap<(u32, Option<u16>), Vec<u32>>,
    /// Atoms by variable, value part, slot (instance objects then value
    /// objects) and the object there.
    by_slot: FastMap<(u32, Option<u16>, u8, Object), Vec<u32>>,
}

fn objects_of(fact: &GroundFact) -> impl Iterator<Item = &Object> {
    fact.inv
        .iter()
        .chain(fact.value.iter().flat_map(|v| v.1.iter()))
}

impl AtomTable {
    /// Computes the least fixpoint of h^max and h^add over the reachable
    /// atoms (generalised Bellman-Ford: the rules are re-evaluated while any
    /// atom cost decreases).
    pub fn build(ctx: &Ctx) -> Result<AtomTable, BuildError> {
        Self::build_with(ctx, &[])
    }

    /// [`AtomTable::build`] with the ground atoms `extra` also true at cost
    /// 0 (a node's committed effects, for the per-node lifted h^max). The
    /// one fixpoint core: the static table and every per-node table run it.
    ///
    /// Each round evaluates every schema in order against the atoms reached
    /// so far and then interns what it derives, so each round's results, and
    /// hence the fixpoint and the overflow check, are those of a join that
    /// enumerates every applicable action instance.
    pub fn build_with(ctx: &Ctx, extra: &[GroundFact]) -> Result<AtomTable, BuildError> {
        let mut table = Self::seeded(ctx, extra, None);
        let rules: Vec<Rule> = ctx.task.schemas.iter().map(|s| Rule::new(ctx, s)).collect();
        let costs = scaled_costs(ctx)?;
        let mut changed = true;
        while changed {
            changed = false;
            for (index, rule) in rules.iter().enumerate() {
                let schema = rule.schema;
                let base = schema.var_base;
                let cost = costs[index];
                let mut pending: FastMap<GroundFact, (u32, u32)> = Default::default();
                let mut binding: Vec<Option<Object>> = vec![None; schema.var_count as usize];
                let derived = table.derive(ctx, rule);
                // All heads share the body: empty for one, empty for all.
                table.live[index] |= derived.is_some();
                for (head, rel) in rule.heads.iter().zip(derived.iter().flatten()) {
                    for (row, c) in rel.iter() {
                        if c.top.checked_add(cost).is_none() {
                            return Err(BuildError::CostSum);
                        }
                        let (max, add) = (c.max + cost, c.add.saturating_add(cost));
                        for (&v, &o) in rel.vars.iter().zip(row) {
                            binding[v as usize] = Some(o);
                        }
                        for out in &head.outs {
                            match *out {
                                Out::Cond(i) => {
                                    // An unvalued `none` read: true at cost 0.
                                    let fact = ground_fact(&schema.conditions[i], base, &binding);
                                    if !table.ids.contains_key(&fact) && table.always(&fact) {
                                        pending.insert(fact, (0, 0));
                                    }
                                }
                                Out::Write(i) => {
                                    let w = ground_fact(&schema.assigns[i].fact, base, &binding);
                                    let overridden = w.value.is_none()
                                        && rule.overriders[i].iter().any(|&j| {
                                            let o = &schema.assigns[j].fact;
                                            o.inv.iter().zip(&w.inv).all(|(t, x)| {
                                                object(*t, base, &binding) == Some(*x)
                                            })
                                        });
                                    if overridden {
                                        continue;
                                    }
                                    let slot = pending.entry(w).or_insert((max, add));
                                    slot.0 = slot.0.min(max);
                                    slot.1 = slot.1.min(add);
                                }
                            }
                        }
                    }
                    binding.iter_mut().for_each(|b| *b = None);
                }
                for (fact, (max, add)) in pending {
                    changed |= table.intern(None, fact, max, add);
                }
            }
        }
        Ok(table)
    }

    /// The table before any rule fires: initial values, `extra` and the
    /// instances with an initial value. Fluent rows also go to `rels` when
    /// given.
    fn seeded(
        ctx: &Ctx,
        extra: &[GroundFact],
        mut rels: Option<&mut FastMap<RelKey, Rel>>,
    ) -> AtomTable {
        let task = ctx.task;
        let mut table = AtomTable {
            atoms: Vec::new(),
            ids: Default::default(),
            valued: Default::default(),
            live: vec![false; task.schemas.len()],
            by_part: Default::default(),
            by_slot: Default::default(),
        };
        let mut init: Vec<_> = task.init.iter().collect();
        init.sort();
        for ((var, inv), _) in &init {
            table.valued.insert((*var, inv.clone()));
        }
        for ((var, inv), value) in init {
            if let LValue::Part { part, args } = value {
                let fact = GroundFact {
                    var: *var,
                    inv: inv.clone(),
                    value: Some((*part, args.iter().map(|t| t.as_object()).collect())),
                };
                table.intern(rels.as_deref_mut(), fact, 0, 0);
            }
        }
        for fact in extra {
            table.intern(rels.as_deref_mut(), fact.clone(), 0, 0);
        }
        table
    }

    /// The rule body of `rule` joined, filtered and projected onto each
    /// head's variables (in `rule.heads` order), each row with its cheapest
    /// costs; `None` when the body has no applicable binding. The leaves are
    /// built once; each head runs its own chain of joins over them.
    fn derive(&self, ctx: &Ctx, rule: &Rule) -> Option<Vec<VRel>> {
        let n = rule.schema.var_count as usize;
        let mut ev = Eval {
            table: self,
            ctx,
            rule,
            binding: vec![None; n],
            applied: vec![false; rule.filters.len()],
            uses: vec![0; n],
            in_head: vec![false; n],
        };
        for head in &rule.heads {
            for &v in &head.vars {
                ev.in_head[v as usize] = true;
            }
        }
        for leaf in &rule.leaves {
            for &v in &leaf.vars {
                ev.uses[v as usize] += 1;
            }
        }
        // The unit relation carries the variable-free filters.
        let mut leaves = vec![ev.unit()];
        if leaves[0].len() == 0 {
            return None;
        }
        for leaf in &rule.leaves {
            leaves.push(ev.leaf(leaf));
            if leaves.last().is_some_and(|r| r.len() == 0) {
                return None;
            }
        }
        let (applied, uses) = (ev.applied.clone(), ev.uses.clone());
        let mut out = Vec::with_capacity(rule.heads.len());
        for head in &rule.heads {
            ev.applied.clone_from(&applied);
            ev.uses.clone_from(&uses);
            ev.in_head.iter_mut().for_each(|h| *h = false);
            for &v in &head.vars {
                ev.in_head[v as usize] = true;
            }
            let mut rels: Vec<Cow<VRel>> = leaves.iter().map(Cow::Borrowed).collect();
            while rels.len() > 1 {
                // The sharing pair with the smallest product, else the two
                // smallest relations.
                let mut best: Option<(u128, usize, usize)> = None;
                for i in 0..rels.len() {
                    for j in i + 1..rels.len() {
                        if rels[i].vars.iter().any(|v| rels[j].vars.contains(v)) {
                            let size = rels[i].len() as u128 * rels[j].len() as u128;
                            if best.is_none_or(|b| size < b.0) {
                                best = Some((size, i, j));
                            }
                        }
                    }
                }
                let (i, j) = match best {
                    Some((_, i, j)) => (i, j),
                    None => {
                        let mut order: Vec<usize> = (0..rels.len()).collect();
                        order.sort_by_key(|&k| rels[k].len());
                        (order[0].min(order[1]), order[0].max(order[1]))
                    }
                };
                let b = rels.swap_remove(j);
                let a = rels.swap_remove(i);
                let joined = ev.join(&a, &b);
                if joined.len() == 0 {
                    return None;
                }
                rels.push(Cow::Owned(joined));
            }
            debug_assert!(ev.applied.iter().all(|&a| a));
            out.push(rels.pop().expect("one relation").into_owned());
        }
        Some(out)
    }

    /// Adds the atom or lowers its costs; `true` when anything changed.
    fn intern(
        &mut self,
        rels: Option<&mut FastMap<RelKey, Rel>>,
        fact: GroundFact,
        max: u32,
        add: u32,
    ) -> bool {
        // `Relaxed` makes the `none` of an unvalued instance initial.
        let (max, add) = if self.always(&fact) {
            (0, 0)
        } else {
            (max, add)
        };
        if let Some(&id) = self.ids.get(&fact) {
            let atom = &mut self.atoms[id];
            let better = max < atom.hmax || add < atom.hadd;
            atom.hmax = atom.hmax.min(max);
            atom.hadd = atom.hadd.min(add);
            return better;
        }
        let id = self.atoms.len();
        let part = fact.value.as_ref().map(|v| v.0);
        if let (Some((p, args)), Some(rels)) = (&fact.value, rels) {
            let mut row = fact.inv.clone();
            row.extend(args.iter().copied());
            rels.entry(RelKey::Fluent(fact.var, *p))
                .or_default()
                .push(row);
        }
        self.by_part
            .entry((fact.var, part))
            .or_default()
            .push(id as u32);
        for (slot, o) in objects_of(&fact).enumerate() {
            self.by_slot
                .entry((fact.var, part, slot as u8, *o))
                .or_default()
                .push(id as u32);
        }
        self.ids.insert(fact.clone(), id);
        self.atoms.push(Atom {
            fact,
            hmax: max,
            hadd: add,
        });
        true
    }

    /// Number of reached atoms (the always-true `none` aside).
    pub fn num_atoms(&self) -> usize {
        self.atoms.len()
    }

    fn lookup(&self, fact: &GroundFact) -> Option<&Atom> {
        self.ids.get(fact).map(|&id| &self.atoms[id])
    }

    /// An instance without an initial value that no reached action names has
    /// its `none` true at cost 0.
    fn always(&self, fact: &GroundFact) -> bool {
        fact.value.is_none() && !self.valued.contains(&(fact.var, fact.inv.clone()))
    }

    /// The scaled h^max of `fact`; `None` when no plan reaches it.
    pub fn hmax_of(&self, fact: &GroundFact) -> Option<u32> {
        match self.lookup(fact) {
            Some(a) => Some(a.hmax),
            None => self.always(fact).then_some(0),
        }
    }

    /// The scaled (saturating) h^add of `fact`.
    pub fn hadd_of(&self, fact: &GroundFact) -> Option<u32> {
        match self.lookup(fact) {
            Some(a) => Some(a.hadd),
            None => self.always(fact).then_some(0),
        }
    }

    /// Per schema: some ground instance is relaxed-reachable.
    pub fn live(&self) -> &[bool] {
        &self.live
    }

    /// The least h^max (`add = false`) or h^add (`add = true`) over the
    /// reached atoms `fact`, scoped to `step`, admits under the plan's
    /// bindings (class domains respected, non-codesignation not). `None`
    /// when it admits none. A `none` over a class-bound instance may also be
    /// an unreached always-true atom; then the bound is 0.
    pub fn min_over(
        &self,
        ctx: &Ctx,
        plan: &Plan,
        step: usize,
        fact: &LFact,
        add: bool,
    ) -> Option<u32> {
        let _ = ctx;
        let b = &plan.bindings;
        let (part, args): (Option<u16>, &[Term]) = match &fact.value {
            LValue::None => (None, &[]),
            LValue::Part { part, args } => (Some(*part), args),
        };
        let mut terms = Vec::new();
        for t in fact.inv.iter().chain(args) {
            terms.push(match t {
                Term::Object(o) => Resolved::Object(*o),
                Term::Variable(_) if step == GOAL_ID => return None,
                Term::Variable(_) => b.resolve(*t, step),
            });
        }
        // The shortest posting list among the object-bound slots.
        let mut list: Option<&[u32]> = None;
        for (slot, t) in terms.iter().enumerate() {
            if let Resolved::Object(o) = t {
                let l = self
                    .by_slot
                    .get(&(fact.var, part, slot as u8, *o))
                    .map_or(&[][..], |v| v.as_slice());
                if list.is_none_or(|p| l.len() < p.len()) {
                    list = Some(l);
                }
            }
        }
        let all: &[u32] = self
            .by_part
            .get(&(fact.var, part))
            .map_or(&[], |v| v.as_slice());
        let candidates = list.unwrap_or(all);
        let mut best: Option<u32> = None;
        let mut matched = 0usize;
        let mut chosen: Vec<(super::binds::ClassId, Object)> = Vec::new();
        'atoms: for &id in candidates {
            let atom = &self.atoms[id as usize];
            chosen.clear();
            for (t, o) in terms.iter().zip(objects_of(&atom.fact)) {
                match t {
                    Resolved::Object(c) => {
                        if c != o {
                            continue 'atoms;
                        }
                    }
                    Resolved::Class(k) => {
                        if !b.domain(*k).contains(*o)
                            || chosen.iter().any(|(c, p)| c == k && p != o)
                        {
                            continue 'atoms;
                        }
                        chosen.push((*k, *o));
                    }
                }
            }
            matched += 1;
            let cost = if add { atom.hadd } else { atom.hmax };
            best = Some(best.map_or(cost, |c| c.min(cost)));
        }
        if part.is_none() {
            // Virtual always-true atoms: exact for ground instances, a lower
            // bound when classes leave more combinations than reached atoms.
            let classes: Vec<_> = terms
                .iter()
                .filter_map(|t| {
                    if let Resolved::Class(k) = t {
                        Some(*k)
                    } else {
                        None
                    }
                })
                .collect();
            let virtual_possible = if classes.is_empty() {
                let inv: Vec<Object> = terms
                    .iter()
                    .map(|t| match t {
                        Resolved::Object(o) => *o,
                        Resolved::Class(_) => unreachable!(),
                    })
                    .collect();
                matched == 0 && !self.valued.contains(&(fact.var, inv))
            } else {
                let mut distinct = classes.clone();
                distinct.sort_unstable();
                distinct.dedup();
                let product = distinct
                    .iter()
                    .try_fold(1usize, |acc, k| acc.checked_mul(b.domain(*k).len()))
                    .unwrap_or(usize::MAX);
                product > matched
            };
            if virtual_possible {
                return Some(0);
            }
        }
        best
    }
}

impl AtomTable {
    /// The least h^max (`add = false`) or h^add over the reached atoms that
    /// `q` admits in `scope`: each term takes an object of its domain, a
    /// repeated term the same object (non-codesignation ignored). `None`
    /// only when `q` admits no reached atom and, for a `none`, no instance
    /// that may lack an initial value; otherwise a lower bound.
    pub fn min_latom(&self, scope: &Scope, q: &LAtom, add: bool) -> Option<u32> {
        let contains = |t: LTerm, o: Object| match t {
            LTerm::Obj(x) => x == o,
            LTerm::Class(c) => scope.plan.bindings.domain(c).contains(o),
            LTerm::Fresh(j) => scope.fresh[j as usize].contains(o),
        };
        let mut list: Option<&[u32]> = None;
        for (slot, t) in q.args.iter().enumerate() {
            if let LTerm::Obj(o) = t {
                let l = self
                    .by_slot
                    .get(&(q.var, q.part, slot as u8, *o))
                    .map_or(&[][..], |v| v.as_slice());
                if list.is_none_or(|p| l.len() < p.len()) {
                    list = Some(l);
                }
            }
        }
        let all: &[u32] = self
            .by_part
            .get(&(q.var, q.part))
            .map_or(&[], |v| v.as_slice());
        let mut best: Option<u32> = None;
        let mut matched = 0usize;
        let mut chosen: Vec<(LTerm, Object)> = Vec::new();
        'atoms: for &id in list.unwrap_or(all) {
            let atom = &self.atoms[id as usize];
            chosen.clear();
            let mut n = 0;
            for (&t, &o) in q.args.iter().zip(objects_of(&atom.fact)) {
                n += 1;
                if !contains(t, o) {
                    continue 'atoms;
                }
                if !matches!(t, LTerm::Obj(_)) {
                    match chosen.iter().find(|(c, _)| *c == t) {
                        Some((_, p)) if *p != o => continue 'atoms,
                        Some(_) => {}
                        None => chosen.push((t, o)),
                    }
                }
            }
            if n != q.args.len() {
                continue;
            }
            matched += 1;
            let cost = if add { atom.hadd } else { atom.hmax };
            best = Some(best.map_or(cost, |c| c.min(cost)));
        }
        if q.part.is_none() {
            let mut open: Vec<LTerm> = q
                .args
                .iter()
                .copied()
                .filter(|t| !matches!(t, LTerm::Obj(_)))
                .collect();
            open.sort_unstable();
            open.dedup();
            let virtual_possible = if open.is_empty() {
                let inv: Vec<Object> = q
                    .args
                    .iter()
                    .map(|t| match t {
                        LTerm::Obj(o) => *o,
                        _ => unreachable!(),
                    })
                    .collect();
                matched == 0 && !self.valued.contains(&(q.var, inv))
            } else {
                let product = open
                    .iter()
                    .try_fold(1usize, |acc, &t| acc.checked_mul(scope.domain(t).len()))
                    .unwrap_or(usize::MAX);
                product > matched
            };
            if virtual_possible {
                return Some(0);
            }
        }
        best
    }
}

/// The build that enumerates every action instance by a full join (the
/// table's first implementation), kept to test the decomposed build.
#[cfg(test)]
impl AtomTable {
    pub(super) fn build_joined(ctx: &Ctx) -> Result<AtomTable, BuildError> {
        Self::build_joined_with(ctx, &[])
    }

    pub(super) fn build_joined_with(
        ctx: &Ctx,
        extra: &[GroundFact],
    ) -> Result<AtomTable, BuildError> {
        let task = ctx.task;
        let mut rels: FastMap<RelKey, Rel> = Default::default();
        for (predicate, t) in &ctx.static_tables {
            let rel = rels.entry(RelKey::Static(*predicate)).or_default();
            for row in &t.rows {
                rel.push(row.clone());
            }
        }
        let mut table = Self::seeded(ctx, extra, Some(&mut rels));
        let joins = make_joins(ctx);
        let costs = scaled_costs(ctx)?;
        let mut changed = true;
        while changed {
            changed = false;
            for (index, join) in joins.iter().enumerate() {
                let schema = join.schema;
                let cost = costs[index];
                let base = schema.var_base;
                // Cheapest cost found per atom this round: bounded by the
                // number of atoms, not of action instances.
                let mut pending: FastMap<GroundFact, (u32, u32)> = Default::default();
                let mut applied = false;
                let mut overflow = false;
                join.run(&rels, &mut |binding| {
                    let ground_atom = |a: &crate::formula::Atom| crate::formula::Atom {
                        predicate: a.predicate,
                        terms: a
                            .terms
                            .iter()
                            .map(|t| Term::Object(object(*t, base, binding).expect("bound")))
                            .collect(),
                    };
                    if schema
                        .negated_statics
                        .iter()
                        .any(|a| task.static_atoms.contains(&ground_atom(a)))
                    {
                        return true;
                    }
                    let (mut max, mut add) = (0u32, 0u32);
                    let mut nones: Vec<GroundFact> = Vec::new();
                    for c in &schema.conditions {
                        let fact = ground_fact(c, base, binding);
                        let (m, a) = match table.ids.get(&fact) {
                            Some(&id) => (table.atoms[id].hmax, table.atoms[id].hadd),
                            None if fact.value.is_none()
                                && !table.valued.contains(&(fact.var, fact.inv.clone())) =>
                            {
                                nones.push(fact);
                                (0, 0)
                            }
                            // A `none` produced later: retried next round.
                            None => return true,
                        };
                        max = max.max(m);
                        add = add.saturating_add(a);
                    }
                    let Some(max) = max.checked_add(cost) else {
                        overflow = true;
                        return false;
                    };
                    let add = add.saturating_add(cost);
                    let writes: Vec<GroundFact> = schema
                        .assigns
                        .iter()
                        .map(|a| ground_fact(&a.fact, base, binding))
                        .collect();
                    let effects: Vec<GroundFact> = writes
                        .iter()
                        .filter(|w| {
                            !(w.value.is_none()
                                && writes
                                    .iter()
                                    .any(|o| o.value.is_some() && o.var == w.var && o.inv == w.inv))
                        })
                        .cloned()
                        .collect();
                    applied = true;
                    for n in nones {
                        pending.insert(n, (0, 0));
                    }
                    for e in effects {
                        let better = match table.ids.get(&e) {
                            Some(&id) => max < table.atoms[id].hmax || add < table.atoms[id].hadd,
                            None => true,
                        };
                        if better {
                            let slot = pending.entry(e).or_insert((max, add));
                            slot.0 = slot.0.min(max);
                            slot.1 = slot.1.min(add);
                        }
                    }
                    true
                });
                if overflow {
                    return Err(BuildError::CostSum);
                }
                table.live[index] |= applied;
                for (fact, (max, add)) in pending {
                    changed |= table.intern(Some(&mut rels), fact, max, add);
                }
            }
        }
        Ok(table)
    }

    /// How often the task's rules use each construct the decomposition
    /// treats specially: negated statics, equalities, inequalities,
    /// variable-free filters (on the unit relation), `none` conditions over
    /// constants only, schemas with several heads, and `none` writes whose
    /// overriders name other instance variables.
    pub(super) fn coverage(ctx: &Ctx) -> [usize; 7] {
        let mut c = [0; 7];
        for schema in &ctx.task.schemas {
            let rule = Rule::new(ctx, schema);
            for f in &rule.filters {
                match f.check {
                    Check::NotStatic(_) => c[0] += 1,
                    Check::Eq(..) => c[1] += 1,
                    Check::Ne(..) => c[2] += 1,
                    Check::None(_) => c[4] += usize::from(f.vars.is_empty()),
                }
                c[3] += usize::from(f.vars.is_empty());
            }
            c[5] += usize::from(rule.heads.len() > 1);
            for (i, a) in schema.assigns.iter().enumerate() {
                c[6] += rule.overriders[i]
                    .iter()
                    .filter(|&&j| schema.assigns[j].fact.inv != a.fact.inv)
                    .count();
            }
        }
        c
    }

    /// Every atom with its h^max and h^add, in a canonical order.
    pub(super) fn snapshot(&self) -> Vec<(GroundFact, u32, u32)> {
        let mut out: Vec<_> = self
            .atoms
            .iter()
            .map(|a| (a.fact.clone(), a.hmax, a.hadd))
            .collect();
        out.sort_by(|a, b| (a.0.var, &a.0.inv, &a.0.value).cmp(&(b.0.var, &b.0.inv, &b.0.value)));
        out
    }
}
