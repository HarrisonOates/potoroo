//! Offline scoring of dead-plan tests on dumped plans (dead-plan study,
//! `investigation/dead-plans/`). Ignored test; run with
//! `DEAD_SCORE=LIST cargo test --release score_dead_dumps -- --ignored --nocapture`
//! where each line of LIST is `TASK.sas PLAN.json LABEL`. Prints one line per
//! plan: `LABEL test=0/1 ...` for every candidate test.

use super::*;

/// Every `[a, b, ...]` row of the array under `key` in our own JSON.
fn rows(json: &str, key: &str) -> Vec<Vec<i64>> {
    let start = json.find(&format!("\"{key}\": [")).expect("key") + key.len() + 5;
    let mut depth = 0;
    let mut end = start;
    for (i, c) in json[start..].char_indices() {
        match c {
            '[' => depth += 1,
            ']' => {
                if depth == 0 {
                    end = start + i;
                    break;
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    json[start..end]
        .split(']')
        .filter_map(|row| {
            let row = row.trim_start_matches([',', ' ', '[']);
            (!row.is_empty()).then(|| row.split(',').map(|v| v.trim().parse().unwrap()).collect())
        })
        .collect()
}

fn scalar(json: &str, key: &str) -> String {
    let start = json.find(&format!("\"{key}\": ")).expect("key") + key.len() + 4;
    json[start..]
        .split([',', '}'])
        .next()
        .unwrap()
        .trim()
        .to_string()
}

pub(super) fn end(id: i64) -> usize {
    if id < 0 {
        GOAL_ID
    } else {
        id as usize
    }
}

/// Rebuilds a dumped plan (steps, links, closure, open conditions, threats
/// recomputed from scratch).
pub(super) fn load_plan(task: &Task, json: &str) -> PartialPlan {
    let steps: Vec<Step> = rows(json, "steps")
        .iter()
        .map(|r| Step {
            id: r[0] as usize,
            operator: r[1] as usize,
        })
        .collect();
    let mut orderings = Rc::new(BinaryOrderings::new());
    for s in &steps {
        orderings = orderings
            .refine_with_step(
                Ordering::new(INIT_ID, StepTime::AtEnd, s.id, StepTime::AtStart),
                s.id,
            )
            .unwrap();
    }
    for r in rows(json, "order") {
        orderings = orderings
            .refine(Ordering::new(
                r[0] as usize,
                StepTime::AtEnd,
                r[1] as usize,
                StepTime::AtStart,
            ))
            .unwrap();
    }
    let links: Vec<CausalLink> = rows(json, "links")
        .iter()
        .map(|r| CausalLink {
            producer: end(r[0]),
            consumer: end(r[1]),
            condition: Fact::new(r[2] as usize, r[3] as usize),
            effect: None,
        })
        .collect();
    let open: Vec<OpenCondition> = rows(json, "open")
        .iter()
        .rev()
        .map(|r| OpenCondition {
            consumer: end(r[0]),
            condition: Fact::new(r[1] as usize, r[2] as usize),
        })
        .collect();
    let cost = steps.iter().map(|s| task.operators[s.operator].cost).sum();
    let next = steps.len() + 1;
    let mut plan = PartialPlan::assemble(steps, links, open, orderings, vec![], cost, next);
    assert_eq!(plan.cost, scalar(json, "g").parse::<usize>().unwrap());
    plan.positive_threats = scalar(json, "positive_threats") == "true";
    plan
}

#[test]
#[ignore]
fn score_dead_dumps() {
    let Ok(list) = std::env::var("DEAD_SCORE") else {
        return;
    };
    #[allow(clippy::type_complexity)]
    let mut current: Option<(
        String,
        Task,
        Option<gated::Gated>,
        Rc<crate::cutset::FactMutexes>,
        Rc<crate::cutset::FactMutexes>,
    )> = None;
    for line in std::fs::read_to_string(list).unwrap().lines() {
        let mut parts = line.split_whitespace();
        let (Some(task_path), Some(json_path), Some(label)) =
            (parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        if current.as_ref().is_none_or(|c| c.0 != task_path) {
            let task = Task::parse(&std::fs::read_to_string(task_path).unwrap()).unwrap();
            let gated = gated::Gated::new(&task);
            let plain = Rc::new(crate::cutset::FactMutexes::new(&task));
            let (table, _) = crate::h2::compute(&task, crate::h2::Limits::default(), |_| None);
            let h2 = Rc::new(crate::cutset::FactMutexes::new(&task).with_h2(table));
            current = Some((task_path.to_string(), task, gated, plain, h2));
        }
        let (_, task, gated, plain, h2) = current.as_ref().unwrap();
        let json = std::fs::read_to_string(json_path).unwrap();
        let plan = load_plan(task, &json);
        let g = gated.as_ref().is_some_and(|g| g.is_dead(&plan));
        let c = crate::cutset::has_inconsistent_cutset(&plan, task, plain);
        let c2 = crate::cutset::has_inconsistent_cutset(&plan, task, h2);
        let extra = super::dead_check::score_all(task, &plan, h2);
        println!(
            "SCORE {json_path} {label} gated={} cutset={} cutset_h2={} {extra}",
            u8::from(g),
            u8::from(c),
            u8::from(c2)
        );
    }
}
