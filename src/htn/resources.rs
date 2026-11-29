//! HTN-only resource accounting. RSS includes the loaded model and allocator;
//! the soft limit is sampled, not an allocation cap or a child-process limit.
use std::time::{Duration, Instant};

use super::search::{Config, Stats, StopReason};

pub(crate) struct Monitor {
    budget_kib: Option<u64>,
    last: Option<Instant>,
}

fn rss_kib() -> Result<u64, String> {
    let status = std::fs::read_to_string("/proc/self/status")
        .map_err(|e| format!("read Linux RSS for HTN memory budget: {e}"))?;
    status
        .lines()
        .find_map(|line| {
            line.strip_prefix("VmRSS:")?
                .split_whitespace()
                .next()?
                .parse()
                .ok()
        })
        .ok_or_else(|| "Linux process status has no VmRSS".into())
}

impl Monitor {
    pub(crate) fn new(config: &Config) -> Result<Self, String> {
        let budget_kib = config
            .memory_limit_mib
            .map(|n| n.checked_mul(1024).ok_or("HTN memory budget is too large"))
            .transpose()?;
        if budget_kib.is_some() {
            rss_kib()?;
        }
        Ok(Self {
            budget_kib,
            last: None,
        })
    }

    pub(crate) fn check(&mut self, stats: &mut Stats, force: bool) -> Option<StopReason> {
        if !force
            && self
                .last
                .is_some_and(|t| t.elapsed() < Duration::from_millis(10))
        {
            return None;
        }
        self.last = Some(Instant::now());
        match rss_kib() {
            Ok(rss) => {
                stats.peak_rss_kib = stats.peak_rss_kib.max(rss);
                self.budget_kib
                    .filter(|&budget| rss >= budget)
                    .map(|_| StopReason::MemoryLimit)
            }
            // A requested budget must never silently stop being enforced.
            Err(_) => self.budget_kib.map(|_| StopReason::MemoryLimit),
        }
    }
}
