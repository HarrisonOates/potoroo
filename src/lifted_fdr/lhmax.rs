//! Per-node lifted h^max: weighted delete-relaxed reachability from the
//! initial state plus the committed steps' effects, over the lifted schemas.
//!
//! The node's table is [`AtomTable::build_with`] (the same decomposed
//! Datalog fixpoint as the static table) with the committed effects true at
//! cost 0. A committed
//! effect that contains an unbound plan class is a wildcard: every object of
//! the class's domain is materialised for it (the same object for a repeated
//! class), an over-approximation that keeps the bound admissible. Ground
//! atoms live only for the call. The value is the greatest, over open
//! conditions, of the cheapest reached atom the condition admits.

use crate::fasthash::FastMap;
use crate::terms::Object;

use super::atoms::AtomTable;
use super::lcut::{enumerate, goals, LCut};
use super::lterm::{LAtom, LTerm, Scope};
use super::plan::{Ctx, Plan};
use super::relaxed::GroundFact;

/// The ground atoms `a` may stand for under the plan's domains.
fn ground_instances(scope: &Scope, a: &LAtom, arity: usize, out: &mut Vec<GroundFact>) {
    let mut distinct: Vec<LTerm> = Vec::new();
    for &t in &a.args {
        if !matches!(t, LTerm::Obj(_)) && !distinct.contains(&t) {
            distinct.push(t);
        }
    }
    let lists: Vec<Vec<Object>> = distinct
        .iter()
        .map(|&t| scope.domain(t).iter().collect())
        .collect();
    enumerate(&lists, &mut Vec::new(), &mut |choice| {
        let object = |t: LTerm| match t {
            LTerm::Obj(o) => o,
            t => choice[distinct.iter().position(|&d| d == t).expect("collected")],
        };
        let objects: Vec<Object> = a.args.iter().map(|&t| object(t)).collect();
        out.push(GroundFact {
            var: a.var,
            inv: objects[..arity].to_vec(),
            value: a.part.map(|p| (p, objects[arity..].to_vec())),
        });
    });
}

/// The scaled h^max of `plan`: `None` when some open condition admits no
/// atom reachable from the initial state and the committed effects, so the
/// node has no completion.
pub fn node_hmax(lcut: &LCut, ctx: &Ctx, plan: &Plan) -> Option<u64> {
    let scope = Scope::new(ctx, plan);
    let mut committed = Vec::new();
    lcut.starts().committed(&scope, &mut committed);
    let mut extra = Vec::new();
    for a in &committed {
        ground_instances(&scope, a, ctx.task.vars[a.var as usize].arity, &mut extra);
    }
    let mut seen: FastMap<GroundFact, ()> = Default::default();
    extra.retain(|f| seen.insert(f.clone(), ()).is_none());
    // A table that cannot be built (a cost overflow) proves nothing about
    // the node, so it must not be ranked dead: 0 is admissible.
    let Ok(table) = AtomTable::build_with(ctx, &extra) else {
        return Some(0);
    };
    let mut goal_atoms = Vec::new();
    goals(&scope, &mut goal_atoms);
    let mut value = 0u32;
    for g in &goal_atoms {
        value = value.max(table.min_latom(&scope, g, false)?);
    }
    Some(u64::from(value))
}
