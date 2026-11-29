//! Lifted terms and atoms for the lifted LM-cut.
//!
//! A term is an object, an unbound class of the plan's bindings, or a fresh
//! variable standing for "any object of this type" (a schema variable not
//! tied to the plan). Unification over-approximates co-designation under the
//! plan's bindings; subsumption under-approximates it, treating an unbound
//! class as a constant that may denote any object of its domain.

use std::borrow::Cow;

use crate::terms::{Object, Term};

use super::binds::{ClassId, Resolved};
use super::objset::ObjSet;
use super::plan::{Ctx, Plan};
use super::task::{LFact, LValue};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LTerm {
    Obj(Object),
    /// An unbound class, always its representative.
    Class(ClassId),
    /// A fresh variable, typed by [`Scope::fresh`].
    Fresh(u32),
}

/// A schematic state-variable atom: invariant arguments then value arguments.
/// `part: None` is the value `none`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LAtom {
    pub var: u32,
    pub part: Option<u16>,
    pub args: Vec<LTerm>,
}

pub struct Scope<'a> {
    pub ctx: &'a Ctx<'a>,
    pub plan: &'a Plan,
    /// `fresh[i]` is the type domain of `Fresh(i)`.
    pub fresh: Vec<ObjSet>,
}

impl<'a> Scope<'a> {
    pub fn new(ctx: &'a Ctx<'a>, plan: &'a Plan) -> Self {
        Scope {
            ctx,
            plan,
            fresh: Vec::new(),
        }
    }

    /// The term of a plan term in `step`: bound classes become objects.
    pub fn lift_term(&self, step: usize, t: Term) -> LTerm {
        match self.plan.bindings.resolve(t, step) {
            Resolved::Object(o) => LTerm::Obj(o),
            Resolved::Class(c) => LTerm::Class(self.plan.bindings.representative(c)),
        }
    }

    pub fn lift(&self, step: usize, fact: &LFact) -> LAtom {
        let mut args: Vec<LTerm> = fact.inv.iter().map(|&t| self.lift_term(step, t)).collect();
        let part = match &fact.value {
            LValue::None => None,
            LValue::Part { part, args: value } => {
                args.extend(value.iter().map(|&t| self.lift_term(step, t)));
                Some(*part)
            }
        };
        LAtom {
            var: fact.var,
            part,
            args,
        }
    }

    pub fn domain(&self, t: LTerm) -> Cow<'_, ObjSet> {
        match t {
            LTerm::Obj(o) => {
                let mut set = ObjSet::new(self.ctx.num_objects);
                set.insert(o);
                Cow::Owned(set)
            }
            LTerm::Class(c) => Cow::Borrowed(self.plan.bindings.domain(c)),
            LTerm::Fresh(i) => Cow::Borrowed(&self.fresh[i as usize]),
        }
    }

    pub fn new_fresh(&mut self, domain: ObjSet) -> LTerm {
        self.fresh.push(domain);
        LTerm::Fresh(u32::try_from(self.fresh.len() - 1).expect("fresh variable overflow"))
    }

    /// Bound classes as objects, classes as representatives.
    fn norm(&self, t: LTerm) -> LTerm {
        match t {
            LTerm::Class(c) => {
                let b = &self.plan.bindings;
                match b.value(c) {
                    Some(o) => LTerm::Obj(o),
                    None => LTerm::Class(b.representative(c)),
                }
            }
            t => t,
        }
    }
}

/// A substitution of fresh variables.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Subst {
    map: Vec<Option<LTerm>>,
}

impl Subst {
    fn bind(&mut self, i: u32, t: LTerm) {
        let i = i as usize;
        if self.map.len() <= i {
            self.map.resize(i + 1, None);
        }
        self.map[i] = Some(t);
    }

    /// The image of a term, following chains of fresh variables.
    pub fn apply(&self, mut t: LTerm) -> LTerm {
        while let LTerm::Fresh(i) = t {
            match self.map.get(i as usize).copied().flatten() {
                Some(next) => t = next,
                None => break,
            }
        }
        t
    }

    /// The image of a fresh variable, if bound.
    pub fn get(&self, i: u32) -> Option<LTerm> {
        self.map.get(i as usize).copied().flatten()
    }
}

fn same_shape(a: &LAtom, b: &LAtom) -> bool {
    a.var == b.var && a.part == b.part && a.args.len() == b.args.len()
}

/// A most general unifier of two atoms under the plan's bindings, or `None`
/// if no grounding consistent with the bindings makes them equal. Fresh
/// variables of the two atoms share one namespace. Sound as an
/// over-approximation: classes are never rebound, and only pairwise
/// consistency is checked between classes.
pub fn mgu(scope: &Scope, a: &LAtom, b: &LAtom) -> Option<Subst> {
    if !same_shape(a, b) {
        return None;
    }
    let mut subst = Subst::default();
    // Narrowed domains of fresh variables that were unified together.
    let mut narrowed: Vec<Option<ObjSet>> = vec![None; scope.fresh.len()];
    let cur = |narrowed: &Vec<Option<ObjSet>>, i: u32| -> ObjSet {
        narrowed[i as usize]
            .clone()
            .unwrap_or_else(|| scope.fresh[i as usize].clone())
    };
    let bindings = &scope.plan.bindings;
    for (&l, &r) in a.args.iter().zip(&b.args) {
        let (l, r) = (subst.apply(scope.norm(l)), subst.apply(scope.norm(r)));
        if l == r {
            continue;
        }
        match (l, r) {
            (LTerm::Fresh(i), LTerm::Fresh(j)) => {
                let mut d = cur(&narrowed, i);
                d.intersect_with(&cur(&narrowed, j));
                if d.is_empty() {
                    return None;
                }
                narrowed[j as usize] = Some(d);
                subst.bind(i, LTerm::Fresh(j));
            }
            (LTerm::Fresh(i), t) | (t, LTerm::Fresh(i)) => {
                let ok = match t {
                    LTerm::Obj(o) => cur(&narrowed, i).contains(o),
                    LTerm::Class(c) => cur(&narrowed, i).intersects(bindings.domain(c)),
                    LTerm::Fresh(_) => unreachable!(),
                };
                if !ok {
                    return None;
                }
                subst.bind(i, t);
            }
            (LTerm::Obj(x), LTerm::Obj(y)) => {
                if x != y {
                    return None;
                }
            }
            (LTerm::Obj(o), LTerm::Class(c)) | (LTerm::Class(c), LTerm::Obj(o)) => {
                if !bindings.domain(c).contains(o) {
                    return None;
                }
            }
            (LTerm::Class(x), LTerm::Class(y)) => {
                if bindings.distinct(x).contains(&y)
                    || !bindings.domain(x).intersects(bindings.domain(y))
                {
                    return None;
                }
            }
        }
    }
    Some(subst)
}

pub fn may_unify(scope: &Scope, a: &LAtom, b: &LAtom) -> bool {
    mgu(scope, a, b).is_some()
}

/// Whether every grounding of `specific` (consistent with the bindings) is
/// a grounding of `general`. Fresh variables of `general` are matched; those
/// of `specific` are opaque. Under-approximate.
pub fn subsumes(scope: &Scope, general: &LAtom, specific: &LAtom) -> bool {
    if !same_shape(general, specific) {
        return false;
    }
    let mut matched: Vec<Option<LTerm>> = vec![None; scope.fresh.len()];
    for (&g, &s) in general.args.iter().zip(&specific.args) {
        let (g, s) = (scope.norm(g), scope.norm(s));
        match g {
            // A constant covers only itself (bound classes are objects).
            LTerm::Obj(_) | LTerm::Class(_) => {
                if g != s {
                    return false;
                }
            }
            LTerm::Fresh(i) => match matched[i as usize] {
                // A repeated variable needs its images forced equal.
                Some(prev) => {
                    if prev != s {
                        return false;
                    }
                }
                None => {
                    if !scope.domain(s).is_subset(&scope.fresh[i as usize]) {
                        return false;
                    }
                    matched[i as usize] = Some(s);
                }
            },
        }
    }
    true
}

/// The atom with fresh variables renumbered by first occurrence, and the
/// remap: `remap[new]` is the old index.
pub fn canonical(a: &LAtom) -> (LAtom, Vec<u32>) {
    let mut remap: Vec<u32> = Vec::new();
    let args = a
        .args
        .iter()
        .map(|&t| match t {
            LTerm::Fresh(old) => {
                let new = match remap.iter().position(|&o| o == old) {
                    Some(n) => n,
                    None => {
                        remap.push(old);
                        remap.len() - 1
                    }
                };
                LTerm::Fresh(u32::try_from(new).expect("fresh variable overflow"))
            }
            t => t,
        })
        .collect();
    (
        LAtom {
            var: a.var,
            part: a.part,
            args,
        },
        remap,
    )
}
