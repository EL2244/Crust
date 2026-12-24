//! The real world and the ideal world for F(x) = P(x) xor Q(x).

use crate::rng::Rng;
use std::collections::HashMap;

/// The two sides: an array of two things holds the one for P and the one for Q.
pub const P: usize = 0;
pub const Q: usize = 1;

/// What a distinguisher can ask.
pub trait World {
    /// F(x).
    fn sum(&mut self, x: usize) -> usize;
    /// P(x) and Q(x).
    fn forward(&mut self, x: usize) -> [usize; 2];
    /// The preimage of y under P or Q.
    fn inverse(&mut self, side: usize, y: usize) -> usize;
}

pub struct Real([Vec<usize>; 2]);

impl Real {
    pub fn new(size: usize, mut rng: Rng) -> Self {
        Real([rng.permutation(size), rng.permutation(size)])
    }
}

impl World for Real {
    fn sum(&mut self, x: usize) -> usize {
        self.0[P][x] ^ self.0[Q][x]
    }
    fn forward(&mut self, x: usize) -> [usize; 2] {
        [self.0[P][x], self.0[Q][x]]
    }
    fn inverse(&mut self, side: usize, y: usize) -> usize {
        self.0[side].iter().position(|&v| v == y).unwrap()
    }
}

/// The values of P and Q that have been fixed so far.
#[derive(Default)]
pub struct Table {
    /// N, the number of strings.
    pub size: usize,
    pub pairs: Vec<[usize; 2]>,
    outputs: HashMap<usize, [usize; 2]>,
    inputs: [HashMap<usize, usize>; 2],
}

impl Table {
    pub fn new(size: usize) -> Self {
        Table { size, ..Default::default() }
    }
    pub fn theta(&self) -> f64 {
        self.pairs.len() as f64 / self.size as f64
    }
    pub fn contains(&self, x: usize) -> bool {
        self.outputs.contains_key(&x)
    }
    pub fn used(&self, side: usize, y: usize) -> bool {
        self.inputs[side].contains_key(&y)
    }
    pub fn add(&mut self, x: usize, pair: [usize; 2]) {
        assert!(self.outputs.insert(x, pair).is_none());
        for side in [P, Q] {
            assert!(self.inputs[side].insert(pair[side], x).is_none());
        }
        self.pairs.push(pair);
    }
}

/// A source of weights. It may return random values, as long as their means are the weights.
pub trait Weights {
    /// Called before each new query. Returns a bound on the products that a trial can meet.
    fn prepare(&mut self, table: &Table) -> f64;
    /// The weight of an output, which is 0 if the output is used.
    fn alpha(&mut self, table: &Table, side: usize, y: usize, rng: &mut Rng) -> f64;
    /// The weight of a sum.
    fn h(&mut self, table: &Table, z: usize, rng: &mut Rng) -> f64;
}

/// A random function, and a simulator that answers by rejection sampling from given weights.
pub struct Ideal<W> {
    pub table: Table,
    pub weights: W,
    pub function_calls: usize,
    function: HashMap<usize, usize>,
    rng: Rng,
}

impl<W> Ideal<W> {
    pub fn new(size: usize, weights: W, rng: Rng) -> Self {
        Ideal { table: Table::new(size), weights, function_calls: 0, function: HashMap::new(), rng }
    }
}

impl<W: Weights> World for Ideal<W> {
    fn sum(&mut self, x: usize) -> usize {
        self.function_calls += 1;
        *self.function.entry(x).or_insert_with(|| self.rng.below(self.table.size))
    }

    fn forward(&mut self, x: usize) -> [usize; 2] {
        if let Some(&pair) = self.table.outputs.get(&x) {
            return pair;
        }
        let bound = self.weights.prepare(&self.table);
        loop {
            let z = self.sum(x);
            let Ideal { table, weights, rng, .. } = self;
            let a = rng.below(table.size);
            let weight = weights.alpha(table, P, a, rng) * weights.alpha(table, Q, a ^ z, rng);
            if rng.unit() * bound < weight {
                table.add(x, [a, a ^ z]);
                return [a, a ^ z];
            }
        }
    }

    fn inverse(&mut self, side: usize, y: usize) -> usize {
        if let Some(&x) = self.table.inputs[side].get(&y) {
            return x;
        }
        let bound = self.weights.prepare(&self.table);
        loop {
            let x = self.rng.below(self.table.size);
            if self.table.contains(x) {
                continue;
            }
            let z = self.sum(x);
            let Ideal { table, weights, rng, .. } = self;
            let weight = weights.alpha(table, 1 - side, y ^ z, rng) * weights.h(table, z, rng);
            if rng.unit() * bound < weight {
                table.add(x, if side == P { [y, y ^ z] } else { [y ^ z, y] });
                return x;
            }
        }
    }
}
