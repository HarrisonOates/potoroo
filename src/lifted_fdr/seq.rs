//! A short persistent sequence as one shared, exactly sized slice: cloning
//! copies a pointer, and changing it copies the whole slice. For a plan's
//! open conditions (a few dozen 4-byte entries) this holds far less than a
//! linked chain, whose nodes cost 48 bytes each, and it is iterated in the
//! same order as the chain it replaces (newest first).

use std::rc::Rc;

#[derive(Debug, Clone)]
pub struct Seq<T>(Option<Rc<[T]>>);

impl<T> Default for Seq<T> {
    fn default() -> Self {
        Seq(None)
    }
}

impl<T: Copy + PartialEq> Seq<T> {
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.0.as_deref().unwrap_or(&[])
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// Puts `items` in front, in their order (as consing them in reverse).
    pub fn prepend(&mut self, items: &[T]) {
        if items.is_empty() {
            return;
        }
        self.0 = Some(items.iter().chain(self.as_slice()).copied().collect());
    }

    /// Puts `x` in front.
    pub fn cons(&mut self, x: T) {
        self.prepend(&[x]);
    }

    /// Without the first occurrence of `x` (the same when absent).
    pub fn remove(&self, x: &T) -> Seq<T> {
        let s = self.as_slice();
        match s.iter().position(|y| y == x) {
            None => self.clone(),
            Some(_) if s.len() == 1 => Seq(None),
            Some(p) => Seq(Some(s[..p].iter().chain(&s[p + 1..]).copied().collect())),
        }
    }

    /// Counts the slice ([`super::memstat`]).
    pub fn walk(&self, m: &mut super::memstat::Mem, kind: &'static str) {
        if let Some(s) = &self.0 {
            m.slice(kind, s);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Seq;
    use crate::chain;

    #[test]
    fn matches_a_chain() {
        let mut s: Seq<u32> = Seq::default();
        let mut c = None;
        for x in [3, 1, 4, 1, 5] {
            s.cons(x);
            c = chain::cons(x, c);
        }
        s.prepend(&[9, 2, 6]);
        for x in [6, 2, 9] {
            c = chain::cons(x, c);
        }
        assert!(s.iter().eq(chain::iter(&c)));
        for x in [1, 7, 9, 5] {
            s = s.remove(&x);
            c = chain::remove(&c, &x);
            assert!(s.iter().eq(chain::iter(&c)));
        }
        let shared = s.clone();
        s.cons(8);
        assert_eq!(shared.len() + 1, s.len());
        for x in [8, 2, 6, 4, 1, 3] {
            s = s.remove(&x);
        }
        assert!(s.is_empty());
    }
}
