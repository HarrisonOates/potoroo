//! Link and ordering nogoods for the f = cost plateau
//! (`POTOROO_LFDR_LEARN=1`, with `POTOROO_LFDR_ZEROMODE=lifted` and
//! `POTOROO_LFDR_ZERO=N`).
//!
//! A plan `Q` the lifted zero-step check proves has no completion with its
//! own steps is kept. A later plan `P` with the same steps whose constraints
//! entail `Q`'s, under a bijection of their steps, has no such completion
//! either: every completion of `P` satisfies `Q`'s links, orderings and
//! bindings, so it would be one of `Q`'s. Every completion of `P` therefore
//! adds a step, and `P` is ranked at its cost plus the cheapest step cost
//! (raised, never pruned).
//!
//! The bijection is forced. Each (consumer, condition) has at most one link,
//! and every step was added as the producer of a link, so walking `Q`'s links
//! back from the goal names, for each `Q` step, the `P` step that must play
//! its part. `P` entails `Q` when, under that map:
//!
//! * every link of `Q` is a link of `P` (same producer assignment);
//! * every ordering of `Q` is in the transitive closure of `P`'s;
//! * every binding of `Q` holds in `P`: bound slots equal, co-designated
//!   slots co-designated, each class's domain within `Q`'s, and classes `Q`
//!   keeps apart necessarily apart.
//!
//! Extra steps in `P` could support an open condition `Q` cannot, so the
//! step multisets must be equal.

use std::rc::Rc;

use crate::fasthash::FastMap;
use crate::orderings::StepTime;
use crate::terms::{Term, Variable};

use super::binds::{ClassId, Resolved};
use super::plan::{Ctx, Link, Plan, FROM_INIT, GOAL_ID, INIT_ID};

/// A plan proved to have no completion with its own steps.
struct Nogood {
    plan: Rc<Plan>,
    /// `Q`'s links, each after the link that maps its consumer.
    links: Vec<Link>,
    /// The transitive reduction of `Q`'s orderings over real steps.
    before: Vec<(u32, u32)>,
    /// Features of `Q`'s links, and of its links and bound slots
    /// ([`Index`]): an entailing plan has them all.
    link_mask: Mask,
    counts: Counts,
}

/// A 256-bit set of hashed features.
type Mask = [u64; 4];

/// Feature counts in 64 hashed cells, saturating: an entailing plan has at
/// least `Q`'s count in every cell (sums and saturation keep `≤`).
type Counts = [u8; 64];

fn count(counts: &mut Counts, key: (u32, u32, u32, u32)) {
    let cell = (mix(key) >> 40) as usize & 63;
    counts[cell] = counts[cell].saturating_add(1);
}

fn covers(p: &Counts, q: &Counts) -> bool {
    p.iter().zip(q).all(|(a, b)| a >= b)
}

fn mix(key: (u32, u32, u32, u32)) -> u64 {
    let mut x = ((key.0 as u64) << 32 | key.1 as u64)
        ^ ((key.2 as u64) << 32 | key.3 as u64).rotate_left(17);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

fn feature(mask: &mut Mask, key: (u32, u32, u32, u32)) {
    // splitmix64 over the packed key.
    let mut x = ((key.0 as u64) << 32 | key.1 as u64)
        ^ ((key.2 as u64) << 32 | key.3 as u64).rotate_left(17);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^= x >> 31;
    let bit = (x >> 32) as usize & 255;
    mask[bit >> 6] |= 1 << (bit & 63);
}

/// Bits of `q` missing from `p`.
fn missing(q: &Mask, p: &Mask) -> u32 {
    (0..4).map(|i| (q[i] & !p[i]).count_ones()).sum()
}

/// Nogoods by sorted schema multiset.
#[derive(Default)]
pub struct Store {
    buckets: FastMap<Vec<u32>, Vec<Nogood>>,
    pub stored: usize,
    pub tried: usize,
}

/// A plan's links by (consumer, condition), for matching, and its
/// features: each link's (consumer schema, condition, producer assignment,
/// producer schema), kept by the step map, and each bound slot's (schema,
/// variable, object), kept by entailment.
pub struct Index {
    key: Vec<u32>,
    links: FastMap<(usize, u16), Link>,
    link_mask: Mask,
    counts: Counts,
}

impl Index {
    pub fn new(ctx: &Ctx, plan: &Plan) -> Index {
        let mut key: Vec<u32> = plan.bindings.steps().iter().copied().collect();
        key.sort_unstable();
        let mut links: FastMap<(usize, u16), Link> = Default::default();
        let mut link_mask = Mask::default();
        let mut counts = [0u8; 64];
        let schema = |s: usize| {
            if s == GOAL_ID || s == INIT_ID {
                u32::MAX
            } else {
                plan.bindings.steps()[s - 1]
            }
        };
        for link in crate::chain::iter(&plan.links) {
            let previous = links.insert((link.consumer(), link.cond), *link);
            debug_assert!(previous.is_none(), "two links on one condition");
            let key = (
                schema(link.consumer()),
                link.cond as u32,
                link.assign as u32,
                schema(link.producer()),
            );
            feature(&mut link_mask, key);
            count(&mut counts, key);
        }
        let n = plan.num_steps();
        for s in 1..=n {
            let sc = ctx.schema_of(plan, s);
            for i in 0..sc.var_count {
                if let Resolved::Object(o) = plan
                    .bindings
                    .resolve(Term::Variable(Variable(sc.var_base + i)), s)
                {
                    count(
                        &mut counts,
                        (u32::MAX - 1, plan.bindings.steps()[s - 1], i, o.0),
                    );
                }
            }
        }
        // Ordered pairs by their schemas.
        let o = &plan.orderings;
        for a in 1..=n {
            for b in 1..=n {
                if a != b && !o.possibly_after(a, StepTime::AtEnd, b, StepTime::AtStart) {
                    count(
                        &mut counts,
                        (
                            u32::MAX - 2,
                            plan.bindings.steps()[a - 1],
                            plan.bindings.steps()[b - 1],
                            0,
                        ),
                    );
                }
            }
        }
        Index {
            key,
            links,
            link_mask,
            counts,
        }
    }
}

impl Store {
    pub fn insert(&mut self, ctx: &Ctx, plan: Rc<Plan>) {
        let index = Index::new(ctx, &plan);
        let n = plan.num_steps();
        // Links in goal-first breadth-first order of their consumers.
        let mut by_consumer: FastMap<usize, Vec<Link>> = Default::default();
        for link in crate::chain::iter(&plan.links) {
            by_consumer.entry(link.consumer()).or_default().push(*link);
        }
        for list in by_consumer.values_mut() {
            list.sort_by_key(|l| l.cond);
        }
        let mut links = Vec::with_capacity(index.links.len());
        let mut seen = vec![false; n + 1];
        let mut queue = std::collections::VecDeque::from([GOAL_ID]);
        while let Some(consumer) = queue.pop_front() {
            for link in by_consumer.get(&consumer).map_or(&[][..], |v| v.as_slice()) {
                links.push(*link);
                let p = link.producer();
                if p != INIT_ID && !seen[p] {
                    seen[p] = true;
                    queue.push_back(p);
                }
            }
        }
        if links.len() != index.links.len() || (1..=n).any(|s| !seen[s]) {
            // A step not reached from the goal: no forced map. Not kept.
            return;
        }
        let o = &plan.orderings;
        let lt = |a: usize, b: usize| !o.possibly_after(a, StepTime::AtEnd, b, StepTime::AtStart);
        let mut before = Vec::new();
        for a in 1..=n {
            for b in 1..=n {
                if a != b && lt(a, b) && !(1..=n).any(|c| c != a && c != b && lt(a, c) && lt(c, b))
                {
                    before.push((a as u32, b as u32));
                }
            }
        }
        // Nogoods this one is entailed by are redundant.
        let bucket = self.buckets.entry(index.key.clone()).or_default();
        let before_len = bucket.len();
        bucket.retain(|q| {
            !(covers(&q.counts, &index.counts)
                && entails_nogood(ctx, q, &plan, &index, &links, &before))
        });
        self.stored -= before_len - bucket.len();
        self.stored += 1;
        self.buckets.entry(index.key).or_default().push(Nogood {
            plan,
            links,
            before,
            link_mask: index.link_mask,
            counts: index.counts,
        });
    }

    /// Whether some stored nogood is entailed by `plan`.
    pub fn matches(&mut self, ctx: &Ctx, plan: &Plan, index: &Index) -> bool {
        let Some(bucket) = self.buckets.get(&index.key) else {
            return false;
        };
        for q in bucket {
            if !covers(&index.counts, &q.counts) {
                continue;
            }
            self.tried += 1;
            if entails(ctx, plan, index, q) {
                return true;
            }
        }
        false
    }

    pub fn is_empty(&self) -> bool {
        self.stored == 0
    }

    /// Whether any nogood has `plan`'s step multiset (before building an
    /// [`Index`]).
    pub fn has_bucket(&self, plan: &Plan) -> bool {
        let mut key: Vec<u32> = plan.bindings.steps().iter().copied().collect();
        key.sort_unstable();
        self.buckets.get(&key).is_some_and(|b| !b.is_empty())
    }
}

fn entails(ctx: &Ctx, p: &Plan, index: &Index, q: &Nogood) -> bool {
    let qp = &*q.plan;
    let n = qp.num_steps();
    // Q step -> P step, and its inverse.
    let mut map = vec![0usize; n + 1];
    let mut taken = vec![false; n + 1];
    let image = |map: &[usize], s: usize| if s == GOAL_ID { GOAL_ID } else { map[s] };
    for l in &q.links {
        let consumer = image(&map, l.consumer());
        debug_assert!(consumer != 0, "consumers are mapped first");
        let Some(m) = index.links.get(&(consumer, l.cond)) else {
            return false;
        };
        if m.assign != l.assign {
            return false;
        }
        if l.assign == FROM_INIT {
            continue;
        }
        let (qs, ps) = (l.producer(), m.producer());
        if map[qs] == 0 {
            if taken[ps] || qp.bindings.steps()[qs - 1] != p.bindings.steps()[ps - 1] {
                return false;
            }
            map[qs] = ps;
            taken[ps] = true;
        } else if map[qs] != ps {
            return false;
        }
    }
    if (1..=n).any(|s| map[s] == 0) {
        return false;
    }
    let o = &p.orderings;
    if !q.before.iter().all(|&(a, b)| {
        !o.possibly_after(
            map[a as usize],
            StepTime::AtEnd,
            map[b as usize],
            StepTime::AtStart,
        )
    }) {
        return false;
    }
    // Bindings: the image of each of Q's unbound classes.
    let (qb, pb) = (&qp.bindings, &p.bindings);
    let mut images: Vec<Option<Resolved>> = vec![None; qb.num_classes()];
    #[allow(clippy::needless_range_loop)]
    for s in 1..=n {
        let schema = ctx.schema_of(qp, s);
        for i in 0..schema.var_count {
            let t = Term::Variable(Variable(schema.var_base + i));
            let r = pb.resolve(t, map[s]);
            match qb.resolve(t, s) {
                Resolved::Object(o) => {
                    if r != Resolved::Object(o) {
                        return false;
                    }
                }
                Resolved::Class(c) => match images[c as usize] {
                    Some(seen) => {
                        if seen != r {
                            return false;
                        }
                    }
                    None => {
                        let within = match r {
                            Resolved::Object(o) => qb.domain(c).contains(o),
                            Resolved::Class(k) => pb.domain(k).is_subset(qb.domain(c)),
                        };
                        if !within {
                            return false;
                        }
                        images[c as usize] = Some(r);
                    }
                },
            }
        }
    }
    let apart = |a: Resolved, b: Resolved| match (a, b) {
        (Resolved::Object(x), Resolved::Object(y)) => x != y,
        (Resolved::Class(k), Resolved::Object(o)) | (Resolved::Object(o), Resolved::Class(k)) => {
            !pb.domain(k).contains(o)
        }
        (Resolved::Class(k), Resolved::Class(m)) => {
            k != m && (pb.distinct(k).contains(&m) || !pb.domain(k).intersects(pb.domain(m)))
        }
    };
    for c in 0..images.len() {
        let Some(a) = images[c] else { continue };
        for &d in qb.distinct(c as ClassId) {
            let d = qb.representative(d);
            if qb.value(d).is_some() {
                // Q removed that object from c's domain, checked above.
                continue;
            }
            match images[d as usize] {
                Some(b) if apart(a, b) => {}
                _ => return false,
            }
        }
    }
    true
}

/// How far `p` is from entailing `q`, for diagnosis: `Q` links absent from
/// `P` under the partial map the remaining links force, `Q` steps left
/// unmapped, orderings and binding slots that fail. `None` when the map
/// conflicts (a producer with two images, or a schema mismatch).
fn distance(ctx: &Ctx, p: &Plan, index: &Index, q: &Nogood) -> Option<[usize; 4]> {
    let qp = &*q.plan;
    let n = qp.num_steps();
    let mut map = vec![0usize; n + 1];
    let mut taken = vec![false; n + 1];
    let mut missing = 0;
    for l in &q.links {
        let consumer = if l.consumer() == GOAL_ID {
            GOAL_ID
        } else {
            map[l.consumer()]
        };
        if consumer == 0 {
            missing += 1;
            continue;
        }
        let Some(m) = index.links.get(&(consumer, l.cond)) else {
            missing += 1;
            continue;
        };
        if m.assign != l.assign {
            missing += 1;
            continue;
        }
        if l.assign == FROM_INIT {
            continue;
        }
        let (qs, ps) = (l.producer(), m.producer());
        if map[qs] == 0 {
            if taken[ps] || qp.bindings.steps()[qs - 1] != p.bindings.steps()[ps - 1] {
                return None;
            }
            map[qs] = ps;
            taken[ps] = true;
        } else if map[qs] != ps {
            missing += 1;
        }
    }
    let unmapped = (1..=n).filter(|&s| map[s] == 0).count();
    let o = &p.orderings;
    let bad_orders = q
        .before
        .iter()
        .filter(|&&(a, b)| {
            let (a, b) = (map[a as usize], map[b as usize]);
            a != 0 && b != 0 && o.possibly_after(a, StepTime::AtEnd, b, StepTime::AtStart)
        })
        .count();
    let (qb, pb) = (&qp.bindings, &p.bindings);
    let mut bad_binds = 0;
    for s in (1..=n).filter(|&s| map[s] != 0) {
        let schema = ctx.schema_of(qp, s);
        for i in 0..schema.var_count {
            let t = Term::Variable(Variable(schema.var_base + i));
            let r = pb.resolve(t, map[s]);
            let ok = match qb.resolve(t, s) {
                Resolved::Object(o) => r == Resolved::Object(o),
                Resolved::Class(c) => match r {
                    Resolved::Object(o) => qb.domain(c).contains(o),
                    Resolved::Class(k) => pb.domain(k).is_subset(qb.domain(c)),
                },
            };
            bad_binds += usize::from(!ok);
        }
    }
    Some([missing, unmapped, bad_orders, bad_binds])
}

impl Store {
    /// A weaker plan than `plan` that may also be dead: `plan` restricted to
    /// the links and orderings of its nearest stored nogood with every step
    /// mapped, when it differs from `plan` in at most `limit` links and
    /// orderings (and at least one). Dead, it covers both.
    pub fn generalise(
        &mut self,
        ctx: &Ctx,
        plan: &Plan,
        index: &Index,
        limit: usize,
    ) -> Option<(Plan, usize)> {
        let bucket = self.buckets.get(&index.key)?;
        let mut best: Option<(usize, usize)> = None;
        for (k, q) in bucket.iter().enumerate() {
            if missing(&q.link_mask, &index.link_mask) as usize > limit {
                continue;
            }
            self.tried += 1;
            let Some([missing, unmapped, orders, _]) = distance(ctx, plan, index, q) else {
                continue;
            };
            let d = missing + orders;
            if unmapped == 0 && d >= 1 && d <= limit && best.is_none_or(|(b, _)| d < b) {
                best = Some((d, k));
                if d == 1 {
                    break;
                }
            }
        }
        let (_, k) = best?;
        let q = &bucket[k];
        let (map, matched) = align(plan, index, q)?;
        let mut inverse = vec![0usize; map.len()];
        for (qs, &ps) in map.iter().enumerate().skip(1) {
            inverse[ps] = qs;
        }
        let qo = &q.plan.orderings;
        let weaker = super::plan::restricted(
            ctx,
            plan,
            |l| matched.contains(&(l.consumer(), l.cond)),
            |a, b| {
                !qo.possibly_after(inverse[a], StepTime::AtEnd, inverse[b], StepTime::AtStart)
                    && !plan
                        .orderings
                        .possibly_after(a, StepTime::AtEnd, b, StepTime::AtStart)
            },
        )?;
        Some((weaker, k))
    }

    /// Replaces nogood `k` of `plan`'s bucket, which `weaker` (proved dead,
    /// from [`Self::generalise`]) is entailed by, with `weaker`.
    pub fn replace(&mut self, ctx: &Ctx, plan: &Plan, k: usize, weaker: Rc<Plan>) {
        let index = Index::new(ctx, plan);
        if let Some(bucket) = self.buckets.get_mut(&index.key) {
            bucket.swap_remove(k);
            self.stored -= 1;
        }
        self.insert(ctx, weaker);
    }

    /// The nearest stored nogood to `plan` by [`distance`] (fewest missing
    /// links, then the rest), and the bucket's size.
    pub fn nearest(&self, ctx: &Ctx, plan: &Plan, index: &Index) -> (usize, Option<[usize; 4]>) {
        let Some(bucket) = self.buckets.get(&index.key) else {
            return (0, None);
        };
        let best = bucket
            .iter()
            .filter_map(|q| distance(ctx, plan, index, q))
            .min();
        (bucket.len(), best)
    }
}

/// The step map [`distance`] forces, total, and the `P` links that are
/// images of `Q` links, by (consumer, condition).
#[allow(clippy::type_complexity)]
fn align(
    p: &Plan,
    index: &Index,
    q: &Nogood,
) -> Option<(Vec<usize>, crate::fasthash::FastSet<(usize, u16)>)> {
    let qp = &*q.plan;
    let n = qp.num_steps();
    let mut map = vec![0usize; n + 1];
    let mut taken = vec![false; n + 1];
    let mut matched: crate::fasthash::FastSet<(usize, u16)> = Default::default();
    for l in &q.links {
        let consumer = if l.consumer() == GOAL_ID {
            GOAL_ID
        } else {
            map[l.consumer()]
        };
        if consumer == 0 {
            continue;
        }
        let Some(m) = index.links.get(&(consumer, l.cond)) else {
            continue;
        };
        if m.assign != l.assign {
            continue;
        }
        if l.assign == FROM_INIT {
            matched.insert((consumer, l.cond));
            continue;
        }
        let (qs, ps) = (l.producer(), m.producer());
        if map[qs] == 0 {
            if taken[ps] || qp.bindings.steps()[qs - 1] != p.bindings.steps()[ps - 1] {
                return None;
            }
            map[qs] = ps;
            taken[ps] = true;
        } else if map[qs] != ps {
            continue;
        }
        matched.insert((consumer, l.cond));
    }
    (1..=n).all(|s| map[s] != 0).then_some((map, matched))
}

/// Whether stored `q` entails the nogood about to be stored (`plan` with its
/// `links` and `before`), so that `q` is redundant.
fn entails_nogood(
    ctx: &Ctx,
    q: &Nogood,
    plan: &Rc<Plan>,
    index: &Index,
    links: &[Link],
    before: &[(u32, u32)],
) -> bool {
    let candidate = Nogood {
        plan: plan.clone(),
        links: links.to_vec(),
        before: before.to_vec(),
        link_mask: index.link_mask,
        counts: index.counts,
    };
    let qindex = Index::new(ctx, &q.plan);
    entails(ctx, &q.plan, &qindex, &candidate)
}
