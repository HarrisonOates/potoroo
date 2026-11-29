//! Lifted LM-cut: start atoms, goals and partial-action achievers over
//! [`LAtom`]s, and the evaluation ([`LCut`]).
//!
//! Everything over-approximates: an achiever list covers every ground
//! achiever of every grounding of the query consistent with the plan's
//! bindings, and the start atoms cover every fact any grounding of a
//! committed step or the initial state could produce.

use std::cell::RefCell;

use crate::fasthash::FastMap;
use crate::formula::Atom;
use crate::terms::{Object, Term, Variable};

use super::atoms::AtomTable;
use super::lterm::{canonical, may_unify, mgu, subsumes, LAtom, LTerm, Scope};
use super::objset::ObjSet;
use super::plan::{Ctx, Plan, GOAL_ID};
use super::relaxed::{BuildError, SCALE};
use super::task::{LFact, LSchema, LValue, LiftedTask};

/// A schema with a term for each of its variables.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartialAction {
    pub schema: u32,
    /// Indexed by `variable - schema.var_base`.
    pub args: Vec<LTerm>,
}

/// (schema, assignment) pairs by (variable, value part).
type AchieverIndex = FastMap<(u32, Option<u16>), Vec<(u32, u16)>>;

/// Assignments by (variable, value part).
pub struct Achievers {
    index: AchieverIndex,
}

fn lterm(schema: &LSchema, args: &[LTerm], t: Term) -> LTerm {
    match t {
        Term::Object(o) => LTerm::Obj(o),
        Term::Variable(Variable(v)) => args[(v - schema.var_base) as usize],
    }
}

fn atom_of(schema: &LSchema, args: &[LTerm], fact: &LFact) -> LAtom {
    let mut out: Vec<LTerm> = fact.inv.iter().map(|&t| lterm(schema, args, t)).collect();
    let part = match &fact.value {
        LValue::None => None,
        LValue::Part { part, args: value } => {
            out.extend(value.iter().map(|&t| lterm(schema, args, t)));
            Some(*part)
        }
    };
    LAtom {
        var: fact.var,
        part,
        args: out,
    }
}

/// Fresh variables' working domains during static filtering.
struct Doms {
    doms: FastMap<u32, ObjSet>,
}

impl Doms {
    fn view(&self, t: LTerm) -> LTerm {
        match t {
            LTerm::Fresh(j) => match self.doms[&j].single() {
                Some(o) => LTerm::Obj(o),
                None => t,
            },
            t => t,
        }
    }

    fn contains(&self, scope: &Scope, t: LTerm, o: Object) -> bool {
        match t {
            LTerm::Obj(x) => x == o,
            LTerm::Class(c) => scope.plan.bindings.domain(c).contains(o),
            LTerm::Fresh(j) => self.doms[&j].contains(o),
        }
    }
}

impl Achievers {
    pub fn new(task: &LiftedTask) -> Achievers {
        let mut index: AchieverIndex = Default::default();
        for (s, schema) in task.schemas.iter().enumerate() {
            for (a, assign) in schema.assigns.iter().enumerate() {
                let part = match &assign.fact.value {
                    LValue::None => None,
                    LValue::Part { part, .. } => Some(*part),
                };
                index
                    .entry((assign.fact.var, part))
                    .or_default()
                    .push((s as u32, a as u16));
            }
        }
        Achievers { index }
    }

    /// Appends the partial actions that may produce some grounding of `q`.
    /// Parameters unbound by unification get new fresh variables of `scope`.
    pub fn achievers(
        &self,
        scope: &mut Scope,
        live: &[bool],
        q: &LAtom,
        out: &mut Vec<PartialAction>,
    ) {
        let Some(list) = self.index.get(&(q.var, q.part)) else {
            return;
        };
        let ctx = scope.ctx;
        for &(s, a) in list {
            if !live[s as usize] {
                continue;
            }
            let schema = &ctx.task.schemas[s as usize];
            let start = scope.fresh.len();
            let args: Vec<LTerm> = (0..schema.var_count)
                .map(|i| scope.new_fresh(ctx.type_set(Variable(schema.var_base + i))))
                .collect();
            let head = atom_of(schema, &args, &schema.assigns[a as usize].fact);
            let accepted = match mgu(scope, &head, q) {
                Some(subst) => {
                    let args: Vec<LTerm> = args.iter().map(|&t| subst.apply(t)).collect();
                    narrow(scope, s, a, start, args)
                }
                None => None,
            };
            match accepted {
                Some(args) => out.push(PartialAction { schema: s, args }),
                None => scope.fresh.truncate(start),
            }
        }
    }
}

/// Static, equality and override filtering of a unified partial action, and
/// domain narrowing of its fresh variables. `start` is the first fresh index
/// owned by this candidate.
fn narrow(
    scope: &mut Scope,
    s: u32,
    assign: u16,
    start: usize,
    args: Vec<LTerm>,
) -> Option<Vec<LTerm>> {
    let ctx = scope.ctx;
    let schema = &ctx.task.schemas[s as usize];
    let mut d = Doms {
        doms: Default::default(),
    };
    for (i, &t) in args.iter().enumerate() {
        if let LTerm::Fresh(j) = t {
            let mut dom = d
                .doms
                .get(&j)
                .cloned()
                .unwrap_or_else(|| scope.fresh[j as usize].clone());
            dom.intersect_with(&ctx.type_set(Variable(schema.var_base + i as u32)));
            if dom.is_empty() {
                return None;
            }
            d.doms.insert(j, dom);
        }
    }
    let term = |t: Term| lterm(schema, &args, t);
    loop {
        let mut changed = false;
        for atom in &schema.statics {
            let views: Vec<LTerm> = atom.terms.iter().map(|&t| d.view(term(t))).collect();
            let rows: Vec<&Vec<Object>> =
                match views.iter().enumerate().find_map(|(k, v)| match v {
                    LTerm::Obj(o) => Some((k, *o)),
                    _ => None,
                }) {
                    Some((k, o)) => match ctx.static_tables.get(&atom.predicate) {
                        Some(t) => t.with(k, o).iter().map(|&r| &t.rows[r as usize]).collect(),
                        None => Vec::new(),
                    },
                    None => ctx.statics.rows(atom.predicate).iter().collect(),
                };
            let mut allowed: FastMap<u32, ObjSet> = Default::default();
            let mut any = false;
            'rows: for row in rows {
                if row.len() != views.len() {
                    continue;
                }
                let mut seen: Vec<(LTerm, Object)> = Vec::new();
                for (v, &o) in views.iter().zip(row) {
                    if !d.contains(scope, *v, o) {
                        continue 'rows;
                    }
                    if !matches!(v, LTerm::Obj(_)) {
                        match seen.iter().find(|(t, _)| t == v) {
                            Some((_, p)) if *p != o => continue 'rows,
                            Some(_) => {}
                            None => seen.push((*v, o)),
                        }
                    }
                }
                any = true;
                for (v, o) in seen {
                    if let LTerm::Fresh(j) = v {
                        allowed
                            .entry(j)
                            .or_insert_with(|| ObjSet::new(ctx.num_objects))
                            .insert(o);
                    }
                }
            }
            if !any {
                return None;
            }
            for (j, set) in allowed {
                let dom = d.doms.get_mut(&j).expect("fresh domain");
                changed |= dom.intersect_with(&set);
                if dom.is_empty() {
                    return None;
                }
            }
        }
        for atom in &schema.negated_statics {
            let views: Vec<LTerm> = atom.terms.iter().map(|&t| d.view(term(t))).collect();
            if views.iter().all(|v| matches!(v, LTerm::Obj(_))) {
                let ground = Atom {
                    predicate: atom.predicate,
                    terms: views
                        .iter()
                        .map(|v| match v {
                            LTerm::Obj(o) => Term::Object(*o),
                            _ => unreachable!(),
                        })
                        .collect(),
                };
                if ctx.statics.contains(&ground) {
                    return None;
                }
            }
        }
        for &(l, r) in &schema.equalities {
            let (l, r) = (d.view(term(l)), d.view(term(r)));
            if l == r {
                continue;
            }
            match (l, r) {
                (LTerm::Obj(_), LTerm::Obj(_)) => return None,
                (LTerm::Obj(o), t) | (t, LTerm::Obj(o)) => {
                    if !d.contains(scope, t, o) {
                        return None;
                    }
                }
                (a, b) => {
                    let dom = |t: LTerm| match t {
                        LTerm::Class(c) => scope.plan.bindings.domain(c).clone(),
                        LTerm::Fresh(j) => d.doms[&j].clone(),
                        LTerm::Obj(_) => unreachable!(),
                    };
                    if !dom(a).intersects(&dom(b)) {
                        return None;
                    }
                }
            }
        }
        for &(l, r) in &schema.inequalities {
            if d.view(term(l)) == d.view(term(r)) {
                return None;
            }
        }
        if !changed {
            break;
        }
    }
    // Commit narrowed domains and singletons.
    let mut remap: FastMap<u32, LTerm> = Default::default();
    let mut out = Vec::with_capacity(args.len());
    for &t in &args {
        out.push(match t {
            LTerm::Fresh(j) => *remap.entry(j).or_insert_with(|| {
                let dom = &d.doms[&j];
                if let Some(o) = dom.single() {
                    LTerm::Obj(o)
                } else if *dom == scope.fresh[j as usize] {
                    t
                } else if j as usize >= start {
                    scope.fresh[j as usize] = dom.clone();
                    t
                } else {
                    scope.new_fresh(dom.clone())
                }
            }),
            t => t,
        });
    }
    // An overridden `none` is no effect once the override is certain.
    let fact = &schema.assigns[assign as usize].fact;
    if fact.value == LValue::None {
        let mine = atom_of(schema, &out, fact);
        let certain = |l: &LAtom, r: &LAtom| {
            l.var == r.var
                && l.args[..fact.inv.len()] == r.args[..fact.inv.len()]
                && l.args[..fact.inv.len()]
                    .iter()
                    .all(|t| matches!(t, LTerm::Obj(_)))
        };
        if schema.assigns.iter().any(|o| {
            matches!(o.fact.value, LValue::Part { .. })
                && certain(&mine, &atom_of(schema, &out, &o.fact))
        }) {
            return None;
        }
    }
    Some(out)
}

/// The schema's conditions under `pa`.
pub fn preconditions(scope: &Scope, pa: &PartialAction, out: &mut Vec<LAtom>) {
    let schema = &scope.ctx.task.schemas[pa.schema as usize];
    out.extend(
        schema
            .conditions
            .iter()
            .map(|c| atom_of(schema, &pa.args, c)),
    );
}

fn ground_atom(var: u32, inv: &[Object], value: &LValue) -> LAtom {
    let mut args: Vec<LTerm> = inv.iter().map(|&o| LTerm::Obj(o)).collect();
    let part = match value {
        LValue::None => None,
        LValue::Part { part, args: value } => {
            args.extend(value.iter().map(|t| LTerm::Obj(t.as_object())));
            Some(*part)
        }
    };
    LAtom { var, part, args }
}

/// Largest instance count for which unvalued instances are listed singly.
const ENUMERATE_LIMIT: usize = 256;

pub(super) fn enumerate(
    lists: &[Vec<Object>],
    inv: &mut Vec<Object>,
    f: &mut impl FnMut(&[Object]),
) {
    match lists.split_first() {
        None => f(inv),
        Some((first, rest)) => {
            for &o in first {
                inv.push(o);
                enumerate(rest, inv, f);
                inv.pop();
            }
        }
    }
}

/// The instances of a variable that may have no initial value.
enum Unvalued {
    /// Every instance has one.
    AllValued,
    /// Few instances: those without one, listed.
    Listed(Vec<Vec<Object>>),
    /// Any instance whose invariant arguments lie in these domains.
    General(Vec<ObjSet>),
}

/// Node-independent start data: the initial facts and the instances whose
/// `none` holds initially.
pub struct StartIndex {
    /// Initial value facts by variable and part.
    init: FastMap<(u32, u16), Vec<LAtom>>,
    unvalued: Vec<Unvalued>,
}

fn all_ground(q: &LAtom) -> Option<Vec<Object>> {
    q.args
        .iter()
        .map(|t| match t {
            LTerm::Obj(o) => Some(*o),
            _ => None,
        })
        .collect()
}

impl StartIndex {
    pub fn new(ctx: &Ctx) -> StartIndex {
        let task = ctx.task;
        let mut init: FastMap<(u32, u16), Vec<LAtom>> = Default::default();
        for ((var, inv), value) in &task.init {
            if let LValue::Part { part, .. } = value {
                init.entry((*var, *part))
                    .or_default()
                    .push(ground_atom(*var, inv, value));
            }
        }
        for list in init.values_mut() {
            list.sort();
        }
        // Instances without an initial value have `none` true. Their
        // invariant arguments range over the objects the variable's facts
        // mention.
        let mut unvalued = Vec::with_capacity(task.vars.len());
        for (v, var) in task.vars.iter().enumerate() {
            let v = v as u32;
            let mut doms: Vec<ObjSet> = (0..var.arity)
                .map(|_| ObjSet::new(ctx.num_objects))
                .collect();
            let mut add = |fact: &LFact| {
                if fact.var == v {
                    for (k, t) in fact.inv.iter().enumerate() {
                        match t {
                            Term::Object(o) => doms[k].insert(*o),
                            Term::Variable(x) => doms[k].union_with(&ctx.type_set(*x)),
                        }
                    }
                }
            };
            for schema in &task.schemas {
                schema.conditions.iter().for_each(&mut add);
                schema.assigns.iter().for_each(|a| add(&a.fact));
            }
            task.goal.iter().for_each(&mut add);
            let valued = task.init.keys().filter(|(x, _)| *x == v).count();
            for (x, inv) in task.init.keys() {
                if *x == v {
                    for (k, o) in inv.iter().enumerate() {
                        doms[k].insert(*o);
                    }
                }
            }
            let total = doms
                .iter()
                .try_fold(1usize, |acc, d| acc.checked_mul(d.len()));
            unvalued.push(if total == Some(valued) {
                Unvalued::AllValued
            } else if total.is_some_and(|t| t <= ENUMERATE_LIMIT) {
                let lists: Vec<Vec<Object>> = doms.iter().map(|d| d.iter().collect()).collect();
                let mut inv: Vec<Object> = Vec::new();
                let mut listed = Vec::new();
                enumerate(&lists, &mut inv, &mut |inv| {
                    if !task.init.contains_key(&(v, inv.to_vec())) {
                        listed.push(inv.to_vec());
                    }
                });
                Unvalued::Listed(listed)
            } else {
                Unvalued::General(doms)
            });
        }
        StartIndex { init, unvalued }
    }

    /// Every committed step's assignments under the plan's bindings.
    pub fn committed(&self, scope: &Scope, out: &mut Vec<LAtom>) {
        let ctx = scope.ctx;
        for step in 1..=scope.plan.num_steps() {
            let schema = ctx.schema_of(scope.plan, step);
            for assign in &schema.assigns {
                out.push(scope.lift(step, &assign.fact));
            }
        }
    }

    /// Whether some grounding of `q` may hold in the node's relaxed start
    /// state: an initial fact, the `none` of an instance without an initial
    /// value, or an assignment of a committed step (`committed`). Exact for
    /// ground `none` atoms; an over-approximation otherwise.
    pub fn reached(&self, scope: &Scope, committed: &[LAtom], q: &LAtom) -> bool {
        if committed.iter().any(|s| may_unify(scope, s, q)) {
            return true;
        }
        let task = scope.ctx.task;
        match q.part {
            Some(part) => {
                if let Some(objs) = all_ground(q) {
                    let n = task.vars[q.var as usize].arity;
                    return match task.init.get(&(q.var, objs[..n].to_vec())) {
                        Some(LValue::Part { part: p, args }) => {
                            *p == part
                                && args
                                    .iter()
                                    .map(|t| t.as_object())
                                    .eq(objs[n..].iter().copied())
                        }
                        _ => false,
                    };
                }
                self.init
                    .get(&(q.var, part))
                    .is_some_and(|l| l.iter().any(|s| may_unify(scope, s, q)))
            }
            None => {
                if let Some(objs) = all_ground(q) {
                    return !task.init.contains_key(&(q.var, objs));
                }
                match &self.unvalued[q.var as usize] {
                    Unvalued::AllValued => false,
                    Unvalued::Listed(list) => list.iter().any(|inv| {
                        let s = LAtom {
                            var: q.var,
                            part: None,
                            args: inv.iter().map(|&o| LTerm::Obj(o)).collect(),
                        };
                        may_unify(scope, &s, q)
                    }),
                    // One fresh variable per position: each distinct term of
                    // `q` needs an object in all of its positions' domains.
                    Unvalued::General(doms) => q.args.iter().all(|&t| {
                        let mut d = scope.domain(t).into_owned();
                        for (k, &t2) in q.args.iter().enumerate() {
                            if t2 == t {
                                d.intersect_with(&doms[k]);
                            }
                        }
                        !d.is_empty()
                    }),
                }
            }
        }
    }
}

/// Every open condition under its consumer.
pub fn goals(scope: &Scope, out: &mut Vec<LAtom>) {
    for open in scope.plan.opens.iter() {
        let fact = scope.ctx.condition(scope.plan, open.consumer(), open.cond);
        debug_assert!(open.consumer() != GOAL_ID || fact.ground());
        out.push(scope.lift(open.consumer(), fact));
    }
}

// ---------------------------------------------------------------------------
// Lifted LM-cut (Wichlacz et al., Algorithm 1; see docs/lifted-lmcut.md).

/// A lifted LM-cut value and its cuts.
#[derive(Debug, Clone)]
pub struct LCutResult {
    /// Scaled (schema costs times `SCALE`).
    pub value: u64,
    /// Each landmark's members and weight, in order.
    pub cuts: Vec<(Vec<PartialAction>, u32)>,
}

/// Groundings of an atom are determined by its canonical form and the
/// domains of its fresh variables, in canonical order.
type Key = (LAtom, Vec<ObjSet>);

fn key(scope: &Scope, a: &LAtom) -> Key {
    let (atom, remap) = canonical(a);
    let doms = remap
        .iter()
        .map(|&old| scope.fresh[old as usize].clone())
        .collect();
    (atom, doms)
}

/// Values keyed by an atom's groundings.
#[derive(Default)]
struct Keyed<V> {
    map: FastMap<LAtom, Vec<(Vec<ObjSet>, V)>>,
}

impl<V: Copy> Keyed<V> {
    fn get(&self, k: &Key) -> Option<V> {
        self.map
            .get(&k.0)?
            .iter()
            .find(|(d, _)| *d == k.1)
            .map(|(_, v)| *v)
    }

    /// `false` when already present.
    fn insert(&mut self, k: Key, v: V) -> bool {
        let list = self.map.entry(k.0).or_default();
        if list.iter().any(|(d, _)| *d == k.1) {
            return false;
        }
        list.push((k.1, v));
        true
    }

    fn clear(&mut self) {
        self.map.clear();
    }
}

impl Keyed<u32> {
    fn add(&mut self, k: Key, v: u32) {
        let list = self.map.entry(k.0).or_default();
        match list.iter_mut().find(|(d, _)| *d == k.1) {
            Some((_, x)) => *x = x.saturating_add(v),
            None => list.push((k.1, v)),
        }
    }
}

/// Per-evaluation buffers.
#[derive(Default)]
struct Scratch {
    committed: Vec<LAtom>,
    goals: Vec<LAtom>,
    queue: Vec<LAtom>,
    /// The explored zone `P0`.
    zone: Vec<LAtom>,
    zone_keys: Keyed<()>,
    /// Non-zero achievers met: (action, Cost(D, a)).
    plus: Vec<(PartialAction, u32)>,
    achievers: Vec<PartialAction>,
    pres: Vec<LAtom>,
    /// Residual record per schema: (partial action as an atom, residual).
    record: Vec<Vec<(LAtom, u32)>>,
    hmax: Keyed<Option<u32>>,
    /// Cut weight spent behind each atom: the sum of the weights of the
    /// cuts whose zone held it.
    spent: Keyed<u32>,
}

pub struct LCut {
    table: AtomTable,
    achievers: Achievers,
    starts: StartIndex,
    costs: Vec<u32>,
    scratch: RefCell<Scratch>,
}

/// The selected precondition of an action.
enum Selected {
    /// The action has no condition: it applies from the start.
    Start,
    Pre {
        atom: LAtom,
        reached: bool,
    },
}

fn as_atom(pa: &PartialAction) -> LAtom {
    LAtom {
        var: pa.schema,
        part: None,
        args: pa.args.clone(),
    }
}

/// [`may_unify`] with `b`'s fresh variables renamed apart from `a`'s.
fn may_unify_apart(scope: &mut Scope, a: &LAtom, b: &LAtom) -> bool {
    let shared = b
        .args
        .iter()
        .any(|t| matches!(t, LTerm::Fresh(_)) && a.args.contains(t));
    if !shared {
        return may_unify(scope, a, b);
    }
    let start = scope.fresh.len();
    let mut renamed: Vec<(LTerm, LTerm)> = Vec::new();
    let mut args = Vec::with_capacity(b.args.len());
    for &t in &b.args {
        args.push(match t {
            LTerm::Fresh(j) => match renamed.iter().find(|(o, _)| *o == t) {
                Some((_, n)) => *n,
                None => {
                    let n = scope.new_fresh(scope.fresh[j as usize].clone());
                    renamed.push((t, n));
                    n
                }
            },
            t => t,
        });
    }
    let b2 = LAtom {
        var: b.var,
        part: b.part,
        args,
    };
    let out = may_unify(scope, a, &b2);
    scope.fresh.truncate(start);
    out
}

impl LCut {
    pub fn new(ctx: &Ctx) -> Result<LCut, BuildError> {
        let table = AtomTable::build(ctx)?;
        let costs = ctx
            .task
            .schemas
            .iter()
            .map(|s| {
                u32::try_from(s.cost)
                    .ok()
                    .and_then(|c| c.checked_mul(SCALE))
                    .ok_or(BuildError::CostRange)
            })
            .collect::<Result<_, _>>()?;
        Ok(LCut {
            table,
            achievers: Achievers::new(ctx.task),
            starts: StartIndex::new(ctx),
            costs,
            scratch: Default::default(),
        })
    }

    pub fn starts(&self) -> &StartIndex {
        &self.starts
    }

    pub fn table(&self) -> &AtomTable {
        &self.table
    }

    /// Scaled schema costs.
    pub fn schema_costs(&self) -> &[u32] {
        &self.costs
    }

    /// `Cost(D, a)`: the least of `a`'s initial schema cost and the residual
    /// entries that may share a grounding with it.
    fn cost(
        scope: &mut Scope,
        record: &[Vec<(LAtom, u32)>],
        initial: &[u32],
        a: &PartialAction,
    ) -> u32 {
        let mut c = initial[a.schema as usize];
        let entries = &record[a.schema as usize];
        if c == 0 || entries.is_empty() {
            return c;
        }
        let atom = as_atom(a);
        for (b, r) in entries {
            if *r < c && may_unify_apart(scope, &atom, b) {
                c = *r;
                if c == 0 {
                    break;
                }
            }
        }
        c
    }

    /// `SelectPre` among `pres`: unreached first, then the highest h^max
    /// (unreachable highest) less the cut weight already spent behind the
    /// atom (`spent`, standing in for ground LM-cut's h^max under reduced
    /// costs), then fewest fresh variables, then the lowest index. Any
    /// choice is admissible.
    fn select(
        &self,
        scope: &Scope,
        committed: &[LAtom],
        memo: &mut Keyed<Option<u32>>,
        spent: &Keyed<u32>,
        pres: &[LAtom],
    ) -> Selected {
        let mut best: Option<(usize, bool, (bool, u32, usize))> = None;
        for (i, q) in pres.iter().enumerate() {
            let reached = self.starts.reached(scope, committed, q);
            let k = key(scope, q);
            let left = spent.get(&k).unwrap_or(0);
            let h = match memo.get(&k) {
                Some(h) => h,
                None => {
                    let h = self.table.min_latom(scope, q, false);
                    memo.insert(k, h);
                    h
                }
            };
            let h = h.map(|h| h.saturating_sub(left));
            let fresh = q
                .args
                .iter()
                .filter(|t| matches!(t, LTerm::Fresh(_)))
                .count();
            // Larger is better: unreached, high h^max, few fresh.
            let rank = (!reached, h.unwrap_or(u32::MAX), usize::MAX - fresh);
            if best.as_ref().is_none_or(|(_, _, r)| rank > *r) {
                best = Some((i, reached, rank));
            }
        }
        match best {
            None => Selected::Start,
            Some((i, reached, _)) => Selected::Pre {
                atom: pres[i].clone(),
                reached,
            },
        }
    }

    /// Lifted LM-cut of `plan` under per-schema scaled costs `initial`
    /// (default: the schema costs). `None` when some open condition is
    /// neither reached nor admits a reachable atom: the node has no
    /// completion.
    pub fn evaluate(&self, ctx: &Ctx, plan: &Plan, initial: Option<&[u32]>) -> Option<LCutResult> {
        let initial = initial.unwrap_or(&self.costs);
        let mut guard = self.scratch.borrow_mut();
        let s = &mut *guard;
        let mut scope = Scope::new(ctx, plan);
        s.committed.clear();
        self.starts.committed(&scope, &mut s.committed);
        s.goals.clear();
        goals(&scope, &mut s.goals);
        s.hmax.clear();
        s.spent.clear();
        s.record.iter_mut().for_each(Vec::clear);
        s.record.resize_with(ctx.task.schemas.len(), Vec::new);
        for g in &s.goals {
            if !self.starts.reached(&scope, &s.committed, g)
                && self.table.min_latom(&scope, g, false).is_none()
            {
                return None;
            }
        }
        let live = self.table.live();
        let mut result = LCutResult {
            value: 0,
            cuts: Vec::new(),
        };
        loop {
            // ExploreGoalZone from the zero-cost goal action.
            s.queue.clear();
            s.zone.clear();
            s.zone_keys.clear();
            s.plus.clear();
            let goal = match self.select(&scope, &s.committed, &mut s.hmax, &s.spent, &s.goals) {
                Selected::Start | Selected::Pre { reached: true, .. } => break,
                Selected::Pre { atom, .. } => atom,
            };
            s.zone_keys.insert(key(&scope, &goal), ());
            s.zone.push(goal.clone());
            s.queue.push(goal);
            let mut connected = false;
            'explore: while let Some(p) = s.queue.pop() {
                s.achievers.clear();
                self.achievers
                    .achievers(&mut scope, live, &p, &mut s.achievers);
                for a in std::mem::take(&mut s.achievers) {
                    let c = Self::cost(&mut scope, &s.record, initial, &a);
                    if c > 0 {
                        s.plus.push((a, c));
                        continue;
                    }
                    s.pres.clear();
                    preconditions(&scope, &a, &mut s.pres);
                    match self.select(&scope, &s.committed, &mut s.hmax, &s.spent, &s.pres) {
                        Selected::Start | Selected::Pre { reached: true, .. } => {
                            connected = true;
                            break 'explore;
                        }
                        Selected::Pre { atom, .. } => {
                            if s.zone_keys.insert(key(&scope, &atom), ()) {
                                s.zone.push(atom.clone());
                                s.queue.push(atom);
                            }
                        }
                    }
                }
            }
            if connected {
                break;
            }
            // FindCut: keep the non-zero achievers whose selected
            // precondition no zone atom subsumes.
            let mut cut: Vec<(PartialAction, u32)> = Vec::new();
            for (a, c) in std::mem::take(&mut s.plus) {
                s.pres.clear();
                preconditions(&scope, &a, &mut s.pres);
                let inside = match self.select(&scope, &s.committed, &mut s.hmax, &s.spent, &s.pres)
                {
                    Selected::Start => false,
                    Selected::Pre { atom, .. } => s.zone.iter().any(|z| subsumes(&scope, z, &atom)),
                };
                if !inside {
                    cut.push((a, c));
                }
            }
            let Some(k) = cut.iter().map(|(_, c)| *c).min() else {
                break;
            };
            result.value += u64::from(k);
            let mut members = Vec::with_capacity(cut.len());
            for (a, c) in cut {
                s.record[a.schema as usize].push((as_atom(&a), c - k));
                members.push(a);
            }
            result.cuts.push((members, k));
            for z in &s.zone {
                s.spent.add(key(&scope, z), k);
            }
        }
        Some(result)
    }
}

/// `TLLMCUT = max(C(c), T(c) + C(c − c_T))` as [`super::tlmcut::bounds`],
/// with `C` the lifted LM-cut: LM-cut, or the token landmarks priced by
/// [`super::tlmcut::token_partition`] over the schemas the atom table
/// reaches plus lifted LM-cut on the costs they leave. The landmarks are
/// over the steps a solution adds and their partition is a feasible dual
/// (`docs/lifted-fdr-tlmcut.md`, L3/L4), and the lifted LM-cut is
/// admissible under any per-schema cost function, so the sum is a lower
/// bound. Infinite when either term proves the plan has no solution.
pub fn tllmcut(lcut: &LCut, tokens: &super::token::Tokens, ctx: &Ctx, plan: &Plan) -> f32 {
    let Some(plain) = lcut.evaluate(ctx, plan, None) else {
        return f32::INFINITY;
    };
    let groups = tokens.deficiencies(ctx, plan, &[], true);
    if groups.is_empty() {
        return super::tlmcut::unscale(plain.value);
    }
    let Some(partition) =
        super::tlmcut::token_partition(tokens, lcut.table().live(), lcut.schema_costs(), &groups)
    else {
        return f32::INFINITY;
    };
    let Some(rest) = lcut.evaluate(ctx, plan, Some(&partition.residual)) else {
        return f32::INFINITY;
    };
    super::tlmcut::unscale(plain.value.max(partition.value + rest.value))
}
