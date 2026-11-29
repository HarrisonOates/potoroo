//! A persistent vector in fixed-size chunks behind `Rc`. Cloning copies one
//! pointer; changing an entry copies its chunk and the chunk list, so a child
//! plan that touches a few entries shares the rest with its parent.
//!
//! The chunk list and each chunk are exactly sized slices, one allocation
//! each: queued plans hold many of them, so neither a `Vec` header
//! allocation nor spare capacity is kept.

use std::rc::Rc;

const CHUNK: usize = 16;

#[derive(Debug, Clone)]
pub struct PVec<T> {
    /// Every chunk but the last holds [`CHUNK`] entries, so the length
    /// follows from the list (no field: plans hold several of these).
    chunks: Rc<[Rc<[T]>]>,
}

impl<T> Default for PVec<T> {
    fn default() -> Self {
        PVec {
            chunks: Rc::new([]),
        }
    }
}

impl<T: Clone> PVec<T> {
    #[inline]
    pub fn len(&self) -> usize {
        match self.chunks.last() {
            Some(last) => (self.chunks.len() - 1) * CHUNK + last.len(),
            None => 0,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.chunks.is_empty()
    }

    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        self.chunks.get(i / CHUNK)?.get(i % CHUNK)
    }

    #[inline]
    pub fn get_mut(&mut self, i: usize) -> &mut T {
        assert!(i < self.len());
        let chunks = Rc::make_mut(&mut self.chunks);
        &mut Rc::make_mut(&mut chunks[i / CHUNK])[i % CHUNK]
    }

    pub fn push(&mut self, value: T) {
        let n = self.chunks.len();
        self.chunks = if self.len().is_multiple_of(CHUNK) {
            let chunk: Rc<[T]> = Rc::new([value]);
            self.chunks
                .iter()
                .cloned()
                .chain(std::iter::once(chunk))
                .collect()
        } else {
            let last: Rc<[T]> = self.chunks[n - 1]
                .iter()
                .cloned()
                .chain(std::iter::once(value))
                .collect();
            self.chunks[..n - 1]
                .iter()
                .cloned()
                .chain(std::iter::once(last))
                .collect()
        };
    }

    /// Pushes every value, copying the chunk list and the last chunk once.
    pub fn extend(&mut self, values: impl IntoIterator<Item = T>) {
        let mut values = values.into_iter().peekable();
        if values.peek().is_none() {
            return;
        }
        let n = self.chunks.len();
        let partial = usize::from(!self.len().is_multiple_of(CHUNK));
        let mut list: Vec<Rc<[T]>> = self.chunks[..n - partial].to_vec();
        let mut last: Vec<T> = Vec::with_capacity(CHUNK);
        if partial == 1 {
            last.extend(self.chunks[n - 1].iter().cloned());
        }
        for v in values {
            last.push(v);
            if last.len() == CHUNK {
                list.push(Rc::from(std::mem::replace(
                    &mut last,
                    Vec::with_capacity(CHUNK),
                )));
            }
        }
        if !last.is_empty() {
            list.push(Rc::from(last));
        }
        self.chunks = Rc::from(list);
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> + '_ {
        self.chunks.iter().flat_map(|c| c.iter())
    }
}

impl<T: Clone> PVec<T> {
    /// Counts the chunk list and chunks ([`super::memstat`]), walking each
    /// element of a newly seen chunk with `each`.
    pub fn walk(
        &self,
        m: &mut super::memstat::Mem,
        kind: &'static str,
        mut each: impl FnMut(&T, &mut super::memstat::Mem),
    ) {
        if !m.slice(kind, &self.chunks) {
            return;
        }
        for c in self.chunks.iter() {
            if m.slice(kind, c) {
                for x in c.iter() {
                    each(x, m);
                }
            }
        }
    }
}

impl<T: Clone> std::ops::Index<usize> for PVec<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("index in bounds")
    }
}

#[cfg(test)]
mod tests {
    use super::PVec;

    #[test]
    fn children_share_untouched_chunks() {
        let mut parent = PVec::default();
        for i in 0..100u32 {
            parent.push(i);
        }
        let mut child = parent.clone();
        *child.get_mut(70) = 7;
        child.push(100);
        assert_eq!(parent[70], 70);
        assert_eq!(child[70], 7);
        assert_eq!(child.len(), 101);
        assert_eq!(parent.len(), 100);
        assert_eq!(
            child.iter().copied().sum::<u32>(),
            (0..101).sum::<u32>() - 70 + 7
        );
    }

    #[test]
    fn extend_matches_push() {
        for start in [0u32, 5, 16, 31] {
            for extra in [0u32, 1, 11, 16, 40] {
                let mut a = PVec::default();
                let mut b = PVec::default();
                for i in 0..start {
                    a.push(i);
                    b.push(i);
                }
                let shared = a.clone();
                for i in start..start + extra {
                    a.push(i);
                }
                b.extend(start..start + extra);
                assert_eq!(a.len(), b.len());
                assert!(a.iter().eq(b.iter()));
                assert!(a.iter().copied().eq(0..start + extra));
                assert!(shared.iter().copied().eq(0..start));
            }
        }
    }
}
