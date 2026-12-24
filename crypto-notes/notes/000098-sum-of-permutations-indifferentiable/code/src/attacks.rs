//! The two published distinguishers against the uniform simulator. Each returns its statistic.
//! The small strings are those below `subspace`, a power of two.

use crate::worlds::{Table, World, P, Q};

/// Asks for a preimage and for its other output, and records both.
fn open(world: &mut dyn World, seen: &mut Table, side: usize, y: usize) -> [usize; 2] {
    let x = world.inverse(side, y);
    let pair = world.forward(x);
    seen.add(x, pair);
    pair
}

/// Kim, ePrint 2026/2092, Algorithm 3. The statistic has mean 0 in the real world.
pub fn kim(world: &mut dyn World, size: usize, subspace: usize) -> f64 {
    let mut seen = Table::new(size);
    for side in [P, Q] {
        for y in 0..subspace {
            if !seen.used(side, y) {
                open(world, &mut seen, side, y);
            }
        }
    }
    let mut excess = 0.0;
    let coset = subspace..2 * subspace;
    for y in coset.clone() {
        if !seen.used(P, y) {
            let unused = subspace - seen.pairs.iter().filter(|p| coset.contains(&p[Q])).count();
            let expected = unused as f64 / (size - seen.pairs.len()) as f64;
            let [a, b] = open(world, &mut seen, P, y);
            excess += (a ^ b < subspace) as u8 as f64 - expected;
        }
    }
    excess
}

/// Gunsing, Bhaumik, Jha, Mennink and Shen, ePrint 2023/840, Section 6.1, with the optional step.
/// The statistic is their count, less its mean in the real world.
pub fn gunsing(world: &mut dyn World, size: usize, subspace: usize) -> f64 {
    let mut seen = Table::new(size);
    for y in 0..subspace {
        open(world, &mut seen, Q, y);
    }
    let mut fresh = (0..size).filter(|&x| !seen.contains(x));
    let chosen: Vec<usize> =
        fresh.by_ref().take(subspace).filter(|&x| world.sum(x) < subspace).collect();
    for x in chosen {
        world.forward(x);
    }
    let count = fresh.take(subspace).filter(|&x| world.forward(x)[P] < subspace).count();
    count as f64 - (subspace * subspace) as f64 / size as f64
}
