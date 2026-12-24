//! Adds up the equations of a grid system without making a choice (Section 2 of the paper, modulo 2).
//!
//! Usage: sweep [largest m]

use std::collections::{BTreeMap, BTreeSet, HashMap};

// ---------------------------------------------------------------- The choiceless program

/// The position of an edge in the order of the edges, and an arbitrary name for one of its unknowns.
/// Names are sorted only to store sets in a normal form. Renaming them just renames every set built.
type Unknown = (u32, u32);

/// The unknowns of an equation, in the order of their edges, and its right-hand side.
type Equation = (Vec<Unknown>, bool);

/// A node stands for a set of equations that all involve the same edges. With no edges left it is a set
/// of right-hand sides, written as a two-bit mask. Otherwise it is a set of pairs (unknown of the first
/// edge, node for the remaining edges).
type Node = usize;
type Pairs = Vec<(Unknown, Node)>;
const EMPTY: Node = 0;
const ZERO: Node = 1;
const ONE: Node = 2;
const BOTH: Node = ZERO | ONE;

/// A decision diagram. Equal sets are stored once.
#[derive(Default)]
struct Diagram {
    root: Node,
    nodes: Vec<Pairs>,
    index: HashMap<Pairs, Node>,
    unions: HashMap<Vec<Node>, Node>,
    sums: HashMap<(Node, Node), Node>,
}

impl Diagram {
    fn new(build: impl FnOnce(&mut Diagram) -> Node) -> Diagram {
        let mut diagram = Diagram { nodes: vec![vec![]; BOTH + 1], ..Default::default() };
        diagram.root = build(&mut diagram);
        diagram
    }

    fn set(&mut self, mut pairs: Pairs) -> Node {
        pairs.retain(|&(_, below)| below != EMPTY);
        if pairs.is_empty() {
            return EMPTY;
        }
        let nodes = &mut self.nodes;
        *self.index.entry(pairs).or_insert_with_key(|pairs| {
            nodes.push(pairs.clone());
            nodes.len() - 1
        })
    }

    fn first_edge(&self, a: Node) -> u32 {
        self.nodes[a].first().map_or(u32::MAX, |&((edge, _), _)| edge)
    }

    /// The node for a nonempty list of equations, leaving out the first few unknowns of each.
    fn list(&mut self, equations: Vec<&Equation>, skip: usize) -> Node {
        if equations[0].0.len() == skip {
            return equations.iter().fold(EMPTY, |sides, q| sides | if q.1 { ONE } else { ZERO });
        }
        let mut groups: BTreeMap<Unknown, Vec<&Equation>> = BTreeMap::new();
        for q in equations {
            groups.entry(q.0[skip]).or_default().push(q);
        }
        let pairs = groups.into_iter().map(|(x, group)| (x, self.list(group, skip + 1))).collect();
        self.set(pairs)
    }

    /// The union of several nodes of one level. It is formed all at once, as they come in no order.
    fn union(&mut self, mut parts: Vec<Node>) -> Node {
        parts.sort();
        parts.dedup();
        if parts.len() <= 1 || parts[0] <= BOTH {
            return parts.iter().fold(EMPTY, |all, a| all | a);
        }
        if let Some(&known) = self.unions.get(&parts) {
            return known;
        }
        let mut groups: BTreeMap<Unknown, Vec<Node>> = BTreeMap::new();
        for &(x, below) in parts.iter().flat_map(|&a| &self.nodes[a]) {
            groups.entry(x).or_default().push(below);
        }
        let pairs = groups.into_iter().map(|(x, group)| (x, self.union(group))).collect();
        let result = self.set(pairs);
        self.unions.insert(parts, result);
        result
    }

    /// All sums of an equation of a and an equation of b in which the unknowns of the shared edges cancel.
    fn sum(&mut self, left: &Diagram, a: Node, right: &Diagram, b: Node) -> Node {
        if a <= BOTH && b <= BOTH {
            return if a == BOTH || b == BOTH { BOTH } else if a == b { ZERO } else { ONE };
        }
        if let Some(&known) = self.sums.get(&(a, b)) {
            return known;
        }
        let (of_a, of_b) = (&left.nodes[a], &right.nodes[b]);
        let result = if left.first_edge(a) < right.first_edge(b) {
            let pairs = of_a.iter().map(|&(x, below)| (x, self.sum(left, below, right, b))).collect();
            self.set(pairs)
        } else if left.first_edge(a) > right.first_edge(b) {
            let pairs = of_b.iter().map(|&(x, below)| (x, self.sum(left, a, right, below))).collect();
            self.set(pairs)
        } else {
            let mut parts = vec![];
            for &(x, below) in of_a {
                if let Ok(i) = of_b.binary_search_by_key(&x, |pair| pair.0) {
                    parts.push(self.sum(left, below, right, of_b[i].1));
                }
            }
            parts.retain(|&part| part != EMPTY);
            self.union(parts)
        };
        self.sums.insert((a, b), result);
        result
    }

    /// The largest number of nodes at one level.
    fn width(&self) -> usize {
        let mut level = BTreeSet::from([self.root]);
        let mut width = 0;
        while !level.is_empty() {
            width = width.max(level.len());
            level = level.iter().flat_map(|&a| &self.nodes[a]).map(|pair| pair.1).collect();
        }
        width
    }
}

/// Takes the equations vertex by vertex. Returns the right-hand sides of the final total, whose
/// left-hand side is 0, and the largest width of a running total.
fn sweep(vertices: impl Iterator<Item = Vec<Equation>>) -> (Node, usize) {
    let mut total = Diagram::new(|_| ZERO);
    let mut width = 0;
    for equations in vertices {
        let next = Diagram::new(|d| d.list(equations.iter().collect(), 0));
        total = Diagram::new(|d| d.sum(&total, total.root, &next, next.root));
        width = width.max(total.width());
    }
    (total.root, width)
}

// ---------------------------------------------------------------- The systems

/// A vertex, edge or face, given by twice its midpoint. Its dimension is the number of odd coordinates.
type Cell = [i32; 3];

/// The cells of one dimension, in lexicographic order. The grid is flat if its height is 0.
fn cells(m: i32, height: i32, dimension: i32) -> Vec<Cell> {
    (0..=2 * m)
        .flat_map(|x| (0..=2 * m).flat_map(move |y| (0..=2 * height).map(move |z| [x, y, z])))
        .filter(|cell| cell.iter().map(|t| t % 2).sum::<i32>() == dimension)
        .collect()
}

/// The positions of the cells in a list that contain a given cell.
fn containing(list: &[Cell], small: Cell) -> Vec<usize> {
    (0..list.len()).filter(|&j| (0..3).all(|i| (list[j][i] - small[i]).abs() <= list[j][i] % 2)).collect()
}

/// The equations of each vertex, one horizontal layer after another. The twist, if any, is at the origin.
fn system(m: i32, height: i32, labeled: bool, twisted: bool) -> impl Iterator<Item = Vec<Equation>> {
    let mut vertices = cells(m, height, 0);
    vertices.sort_by_key(|v| v[2]);
    let edges = cells(m, height, 1);
    let faces = if labeled { cells(m, height, 2) } else { vec![] };
    vertices.into_iter().map(move |v| {
        let faces_at_v: Vec<Cell> = containing(&faces, v).iter().map(|&f| faces[f]).collect();
        let edges_at_v: Vec<(u32, Vec<usize>)> =
            containing(&edges, v).iter().map(|&e| (e as u32, containing(&faces_at_v, edges[e]))).collect();
        let mut equations = vec![];
        for r in 0..1u32 << faces_at_v.len() {
            for z in 0..1u32 << edges_at_v.len() {
                let unknowns = edges_at_v.iter().enumerate().map(|(i, (e, faces_at_e))| {
                    (*e, faces_at_e.iter().fold(z >> i & 1, |name, f| name << 1 | r >> f & 1))
                });
                equations.push((unknowns.collect(), (z.count_ones() % 2 == 1) ^ (twisted && v == [0, 0, 0])));
            }
        }
        equations
    })
}

fn main() {
    let largest = std::env::args().nth(1).map_or(4, |m| m.parse().expect("m must be a number"));
    println!("Largest number of sets at one level of a running total, for m = 2 to {largest}");
    assert!(largest >= 2, "the systems start at m = 2");
    for (name, flat, labeled) in [
        ("three dimensions, no labels", false, false),
        ("two dimensions, labels", true, true),
        ("three dimensions, labels", false, true),
    ] {
        print!("{name:28}");
        for m in 2..=largest {
            let height = if flat { 0 } else { m };
            let (sides, width) = sweep(system(m, height, labeled, false));
            assert_eq!(sides, ZERO, "without a twist, the total is 0 = 0");
            assert_eq!(sweep(system(m, height, labeled, true)), (ONE, width), "with a twist, it is 0 = 1");
            print!("{width:7}");
        }
        println!();
    }
    println!("Every total was 0 = 0 without a twist and 0 = 1 with one.");
}
