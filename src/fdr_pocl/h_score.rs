//! Offline scoring of `LMCUTR` variants on dumped plans (heuristic-gap
//! study, `investigation/heuristic-gap/`). Ignored test; run with
//! `H_SCORE=LIST cargo test --release score_h_dumps -- --ignored --nocapture`
//! where each line of LIST is `TASK.sas PLAN.json TAG`. Prints one line per
//! plan: `HSCORE TAG g=.. open=.. goal=.. pre=..` (LMCUTR with the open
//! conditions as goals, plus the task goal, plus every committed step's
//! conditions).

use super::dead_score::load_plan;
use super::*;

#[test]
#[ignore]
fn score_h_dumps() {
    let Ok(list) = std::env::var("H_SCORE") else {
        return;
    };
    let mut current: Option<(String, Task, crate::lmcut_fdr::FdrLmCut)> = None;
    for line in std::fs::read_to_string(list).unwrap().lines() {
        let mut parts = line.split_whitespace();
        let (Some(task_path), Some(json_path), Some(tag)) =
            (parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        if current.as_ref().is_none_or(|c| c.0 != task_path) {
            let task = Task::parse(&std::fs::read_to_string(task_path).unwrap()).unwrap();
            let lmcut = crate::lmcut_fdr::FdrLmCut::new(&task, ActionCost::Task).unwrap();
            current = Some((task_path.to_string(), task, lmcut));
        }
        let (_, task, lmcut) = current.as_ref().unwrap();
        let plan = load_plan(task, &std::fs::read_to_string(json_path).unwrap());
        let committed: Vec<usize> = plan.steps().map(|s| s.operator).collect();
        let opens: Vec<Fact> = plan.open_conditions().map(|o| o.condition).collect();
        let show = |v: Option<u32>| v.map_or("inf".to_string(), |v| v.to_string());
        let open = lmcut.evaluate_plan(committed.iter().copied(), opens.iter().copied());
        let mut goal: Vec<Fact> = opens.clone();
        goal.extend(task.goals.iter().copied());
        goal.sort_unstable();
        goal.dedup();
        let with_goal = lmcut.evaluate_plan(committed.iter().copied(), goal.iter().copied());
        let mut pre = goal.clone();
        for s in plan.steps() {
            pre.extend(task.operators[s.operator].preconditions());
        }
        pre.sort_unstable();
        pre.dedup();
        let with_pre = lmcut.evaluate_plan(committed.iter().copied(), pre.iter().copied());
        println!(
            "HSCORE {tag} g={} open={} goal={} pre={}",
            plan.cost,
            show(open),
            show(with_goal),
            show(with_pre)
        );
    }
}
