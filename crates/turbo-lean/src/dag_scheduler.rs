use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

pub struct ScheduleNode {
    pub id: usize,
    pub deps: Vec<usize>,
    pub weight: u64,
}

pub trait ModuleScheduleStrategy {
    fn propose_order(&self, nodes: &[ScheduleNode]) -> Vec<usize>;
}

#[derive(Debug, PartialEq, Eq)]
pub enum ScheduleValidationError {
    Duplicate(usize),
    Missing(usize),
    Phantom(usize),
    Inversion { node: usize, dep: usize },
}

pub fn validate_schedule_plan(
    nodes: &[ScheduleNode],
    order: &[usize],
) -> Result<(), ScheduleValidationError> {
    use ScheduleValidationError::*;
    let mut positions: HashMap<_, _> = nodes.iter().map(|node| (node.id, None)).collect();
    for (index, &id) in order.iter().enumerate() {
        let position = positions.get_mut(&id).ok_or(Phantom(id))?;
        if position.replace(index).is_some() {
            return Err(Duplicate(id));
        }
    }
    for node in nodes {
        let index = positions[&node.id].ok_or(Missing(node.id))?;
        for &dep in &node.deps {
            if let Some(position) = positions.get(&dep) {
                let before = position.ok_or(Missing(dep))?;
                if !crate::c_abi::verify_dag_schedule_step(0, 0, 0, before as u64, index as u64) {
                    return Err(Inversion { node: node.id, dep });
                }
            }
        }
    }
    Ok(())
}

pub fn admitted_order(
    strategy: &dyn ModuleScheduleStrategy,
    nodes: &[ScheduleNode],
) -> Result<Vec<usize>, ScheduleValidationError> {
    let mut order = strategy.propose_order(nodes);
    if validate_schedule_plan(nodes, &order).is_err() {
        order = LexTopoBaseline.propose_order(nodes);
        validate_schedule_plan(nodes, &order)?;
    }
    Ok(order)
}

fn topo<P: Ord>(nodes: &[ScheduleNode], priority: impl Fn(usize) -> P) -> Vec<usize> {
    let mut pending: HashMap<_, usize> = nodes.iter().map(|node| (node.id, 0)).collect();
    let mut children = HashMap::<_, Vec<usize>>::new();
    for node in nodes {
        for &dep in &node.deps {
            if pending.contains_key(&dep) {
                children.entry(dep).or_default().push(node.id);
                *pending.get_mut(&node.id).unwrap() += 1;
            }
        }
    }
    let mut ready: BinaryHeap<_> = pending
        .iter()
        .filter(|(_, count)| **count == 0)
        .map(|(&id, _)| (priority(id), Reverse(id)))
        .collect();
    let mut order = Vec::with_capacity(nodes.len());
    while let Some((_, Reverse(id))) = ready.pop() {
        order.push(id);
        for child in children.get(&id).into_iter().flatten() {
            let count = pending.get_mut(child).unwrap();
            *count -= 1;
            if *count == 0 {
                ready.push((priority(*child), Reverse(*child)));
            }
        }
    }
    order
}

pub struct LexTopoBaseline;

impl ModuleScheduleStrategy for LexTopoBaseline {
    fn propose_order(&self, nodes: &[ScheduleNode]) -> Vec<usize> {
        topo(nodes, |_| 0u8)
    }
}

pub struct CriticalPathWeightScheduler {
    pub(crate) levels: HashMap<usize, u64>,
    out_degrees: HashMap<usize, usize>,
}

impl CriticalPathWeightScheduler {
    pub fn new(nodes: &[ScheduleNode]) -> Self {
        let mut by_id = HashMap::<_, Vec<_>>::new();
        for node in nodes {
            by_id.entry(node.id).or_default().push(node);
        }
        let mut out_edges = HashMap::<usize, std::collections::HashSet<usize>>::new();
        for node in nodes {
            for &dep in &node.deps {
                if by_id.contains_key(&dep) {
                    out_edges.entry(dep).or_default().insert(node.id);
                }
            }
        }
        let out_degrees: HashMap<usize, usize> = out_edges
            .into_iter()
            .map(|(dep, dependents)| (dep, dependents.len()))
            .collect();
        let mut levels = HashMap::<usize, u64>::new();
        for id in LexTopoBaseline.propose_order(nodes).into_iter().rev() {
            let weight = by_id[&id].iter().map(|node| node.weight).max().unwrap();
            let level = levels.get(&id).copied().unwrap_or(0).saturating_add(weight);
            levels.insert(id, level);
            for dep in by_id[&id].iter().flat_map(|node| &node.deps) {
                let parent = levels.entry(*dep).or_default();
                *parent = (*parent).max(level);
            }
        }
        Self { levels, out_degrees }
    }
}

impl ModuleScheduleStrategy for CriticalPathWeightScheduler {
    fn propose_order(&self, nodes: &[ScheduleNode]) -> Vec<usize> {
        topo(nodes, |id| {
            (
                self.levels.get(&id).copied().unwrap_or(0),
                self.out_degrees.get(&id).copied().unwrap_or(0),
            )
        })
    }
}

pub fn simulate_bounded_makespan(
    nodes: &[ScheduleNode],
    order: &[usize],
    worker_count: usize,
) -> Result<u64, ScheduleValidationError> {
    validate_schedule_plan(nodes, order)?;
    if order.is_empty() {
        return Ok(0);
    }
    let known: std::collections::HashSet<usize> = nodes.iter().map(|n| n.id).collect();
    let mut weight_by_id: HashMap<usize, u64> = HashMap::with_capacity(known.len());
    let mut deps_by_id: HashMap<usize, Vec<usize>> = HashMap::with_capacity(known.len());
    for node in nodes {
        weight_by_id
            .entry(node.id)
            .and_modify(|w| *w = (*w).max(node.weight))
            .or_insert(node.weight);
        let entry = deps_by_id.entry(node.id).or_default();
        for &dep in &node.deps {
            if known.contains(&dep) {
                entry.push(dep);
            }
        }
    }
    let mut waiting = order.to_vec();
    let mut finish: HashMap<usize, u64> = known.iter().map(|&id| (id, u64::MAX)).collect();
    let mut workers = vec![0u64; worker_count.max(1)];
    let mut now = 0u64;
    let mut peak = 0u64;
    while !waiting.is_empty() {
        let mut dispatched_zero = false;
        for worker in workers.iter_mut().filter(|time| **time <= now) {
            let Some(index) = waiting.iter().position(|&id| {
                deps_by_id[&id].iter().all(|dep| finish[dep] <= now)
            }) else {
                break;
            };
            let id = waiting.remove(index);
            let done_at = now.saturating_add(weight_by_id[&id]);
            *worker = done_at;
            finish.insert(id, done_at);
            peak = peak.max(done_at);
            if done_at == now {
                dispatched_zero = true;
            }
        }
        if !waiting.is_empty() && !dispatched_zero {
            let Some(next_t) = workers.iter().filter(|&&time| time > now).copied().min() else {
                break;
            };
            now = next_t;
        }
    }
    Ok(peak)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ScheduleValidationError::*;

    fn node(id: usize, deps: &[usize], weight: u64) -> ScheduleNode {
        ScheduleNode { id, deps: deps.to_vec(), weight }
    }

    struct DefectiveInversionCandidate;

    impl ModuleScheduleStrategy for DefectiveInversionCandidate {
        fn propose_order(&self, nodes: &[ScheduleNode]) -> Vec<usize> {
            let mut order = LexTopoBaseline.propose_order(nodes);
            for node in nodes {
                for dep in &node.deps {
                    if let Some(parent) = order.iter().position(|id| id == dep) {
                        let child = order.iter().position(|&id| id == node.id).unwrap();
                        order.swap(parent, child);
                        return order;
                    }
                }
            }
            order
        }
    }

    #[test]
    fn contract_mutants_and_fallback() {
        let nodes = [node(1, &[0], 1), node(2, &[1], 2)];
        let bad = DefectiveInversionCandidate.propose_order(&nodes);
        assert_eq!(validate_schedule_plan(&nodes, &bad), Err(Inversion { node: 2, dep: 1 }));
        assert_eq!(admitted_order(&DefectiveInversionCandidate, &nodes), Ok(vec![1, 2]));
        assert_eq!(validate_schedule_plan(&nodes, &[1]), Err(Missing(2)));
        assert_eq!(validate_schedule_plan(&nodes, &[1, 2, 2]), Err(Duplicate(2)));
        assert_eq!(validate_schedule_plan(&nodes, &[1, 2, 3]), Err(Phantom(3)));
        let cycle = [node(7, &[9], 1), node(9, &[7], 1)];
        assert!(admitted_order(&CriticalPathWeightScheduler::new(&cycle), &cycle).is_err());
    }

    #[test]
    fn sparse_ids_with_repeated_records_and_saturated_costs() {
        let nodes = [
            node(30, &[90, 90], 1),
            node(30, &[80], 2),
            node(80, &[], u64::MAX),
            node(90, &[99], 0),
        ];
        let weighted = CriticalPathWeightScheduler::new(&nodes);
        assert_eq!(weighted.levels[&80], u64::MAX);
        assert_eq!(weighted.propose_order(&nodes), [80, 90, 30]);
        assert_eq!(validate_schedule_plan(&nodes, &[80, 90, 30]), Ok(()));
        assert_eq!(validate_schedule_plan(&[], &[]), Ok(()));
        assert_eq!(simulate_bounded_makespan(&nodes, &[80, 90, 30], 2), Ok(u64::MAX));
    }

    #[test]
    fn all_three_node_graphs_and_permutations() {
        for mask in 0..512 {
            let nodes: Vec<_> = (0..3).map(|id| {
                let deps: Vec<_> = (0..3).filter(|dep| mask & (1 << (3 * id + dep)) != 0).collect();
                node(id, &deps, id as u64)
            }).collect();
            let mut feasible = false;
            for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
                let valid = order.iter().enumerate().all(|(index, &id)| {
                    nodes[id].deps.iter().all(|dep| order[..index].contains(dep))
                });
                assert_eq!(validate_schedule_plan(&nodes, &order).is_ok(), valid);
                feasible |= valid;
            }
            let weighted = CriticalPathWeightScheduler::new(&nodes);
            for order in [LexTopoBaseline.propose_order(&nodes), weighted.propose_order(&nodes)] {
                assert_eq!(validate_schedule_plan(&nodes, &order).is_ok(), feasible);
            }
        }
    }

    fn makespan(nodes: &[ScheduleNode], waiting: Vec<usize>) -> u64 {
        simulate_bounded_makespan(nodes, &waiting, 4).unwrap()
    }

    #[test]
    fn four_worker_diamond_with_independent_modules() {
        let mut nodes: Vec<_> = (0..8).map(|id| node(id, &[], 4)).collect();
        nodes.extend([
            node(8, &[], 8), node(9, &[8], 6), node(10, &[8], 3),
            node(11, &[9, 10], 6), node(12, &[11], 4),
        ]);
        let weighted = CriticalPathWeightScheduler::new(&nodes);
        assert_eq!(makespan(&nodes, LexTopoBaseline.propose_order(&nodes)), 32);
        assert_eq!(makespan(&nodes, weighted.propose_order(&nodes)), 24);
        let inverted = DefectiveInversionCandidate.propose_order(&nodes);
        assert!(validate_schedule_plan(&nodes, &inverted).is_err());
    }

    #[test]
    fn out_degree_tiebreak_and_makespan_validation() {
        // Equal critical-path level (4 + 2 = 6), but node 3 fans out into both children (4, 5)
        // whereas nodes 1 and 2 have no dependents. Scheduling 3 first avoids delaying 4 and 5 on 2 workers.
        let nodes = [
            node(1, &[], 6),
            node(2, &[], 6),
            node(3, &[], 4),
            node(4, &[3], 2),
            node(5, &[3], 2),
        ];
        let weighted = CriticalPathWeightScheduler::new(&nodes);
        let w_order = weighted.propose_order(&nodes);
        let l_order = LexTopoBaseline.propose_order(&nodes);
        assert_eq!(w_order[0], 3);
        let w_span = simulate_bounded_makespan(&nodes, &w_order, 2).unwrap();
        let l_span = simulate_bounded_makespan(&nodes, &l_order, 2).unwrap();
        assert!(
            w_span < l_span,
            "expected fan-out tiebreak makespan ({w_span}) < lex baseline ({l_span})"
        );
        assert_eq!(simulate_bounded_makespan(&nodes, &[4, 1, 2, 3, 5], 2), Err(Inversion { node: 4, dep: 3 }));
        assert_eq!(simulate_bounded_makespan(&nodes, &[1, 2, 3, 4], 2), Err(Missing(5)));
        assert_eq!(simulate_bounded_makespan(&nodes, &[1, 2, 3, 4, 4], 2), Err(Duplicate(4)));
        assert_eq!(simulate_bounded_makespan(&nodes, &[1, 2, 3, 4, 99], 2), Err(Phantom(99)));
        assert_eq!(simulate_bounded_makespan(&[], &[], 4), Ok(0));
    }
}
