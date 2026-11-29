//! Retained-heap accounting for queued plans (`POTOROO_LFDR_MEMSTAT=1`):
//! walks every queued entry, counts each shared allocation once, and reports
//! bytes by kind. Sizes follow glibc malloc (16-byte granules, 8-byte header,
//! 32-byte minimum), so totals approximate what the queue really holds.

use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

#[derive(Default)]
pub struct Mem {
    seen: HashSet<usize>,
    pub kinds: BTreeMap<&'static str, (usize, usize)>,
}

/// Bytes malloc uses for a request of `n` bytes.
pub fn malloc_size(n: usize) -> usize {
    if n == 0 {
        return 0;
    }
    ((n + 8).div_ceil(16) * 16).max(32)
}

impl Mem {
    /// Counts an allocation at `ptr` of `bytes` requested once; whether it
    /// was new (so its contents should be walked).
    pub fn alloc(&mut self, kind: &'static str, ptr: *const u8, bytes: usize) -> bool {
        if bytes == 0 || !self.seen.insert(ptr as usize) {
            return false;
        }
        let e = self.kinds.entry(kind).or_default();
        e.0 += 1;
        e.1 += malloc_size(bytes);
        true
    }

    /// An `Rc<T>` allocation (two counts and the value).
    pub fn rc<T>(&mut self, kind: &'static str, rc: &Rc<T>) -> bool {
        self.alloc(
            kind,
            Rc::as_ptr(rc) as *const u8,
            16 + std::mem::size_of::<T>(),
        )
    }

    /// An `Rc<[T]>` allocation.
    pub fn slice<T>(&mut self, kind: &'static str, rc: &Rc<[T]>) -> bool {
        self.alloc(
            kind,
            Rc::as_ptr(rc) as *const u8,
            16 + std::mem::size_of_val::<[T]>(rc),
        )
    }

    /// A `Vec<T>`'s buffer.
    pub fn vec<T>(&mut self, kind: &'static str, v: &Vec<T>) {
        self.alloc(
            kind,
            v.as_ptr() as *const u8,
            v.capacity() * std::mem::size_of::<T>(),
        );
    }

    pub fn total(&self) -> usize {
        self.kinds.values().map(|v| v.1).sum()
    }

    pub fn report(&self, label: &str, plans: usize) {
        eprintln!(
            "memstat {label}: {} bytes retained, {} plans",
            self.total(),
            plans
        );
        for (k, (n, b)) in &self.kinds {
            eprintln!(
                "  {k:<20} {n:>10} allocs {b:>12} bytes {:>8.1} per plan",
                *b as f64 / plans.max(1) as f64
            );
        }
    }
}
