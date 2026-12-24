//! Weights held in arrays, which is possible only for small N.

use crate::rng::Rng;
use crate::worlds::{Table, Weights, P, Q};

#[derive(Clone, Copy)]
pub enum Rule {
    /// The uniform simulator: alpha = 1 on unused outputs, and h = 1.
    Uniform,
    /// alpha = 1 on unused outputs, and h from its equation.
    SumsOnly,
    /// alpha and h from their equations, iterated until no alpha moves by more than this.
    Balanced(f64),
}

pub struct Solved {
    rule: Rule,
    pub alpha: [Vec<f64>; 2],
    pub h: Vec<f64>,
}

/// The Walsh-Hadamard transform, without normalization.
fn walsh(mut f: Vec<f64>) -> Vec<f64> {
    let mut g = f.clone();
    for _ in 0..f.len().ilog2() {
        let (low, high) = f.split_at(f.len() / 2);
        for ((out, a), b) in g.chunks_exact_mut(2).zip(low).zip(high) {
            out[0] = a + b;
            out[1] = a - b;
        }
        std::mem::swap(&mut f, &mut g);
    }
    f
}

/// Given the transforms of f and g, the function z -> (average over a of f(a) g(a xor z)).
fn convolve(f: &[f64], g: &[f64]) -> Vec<f64> {
    let scale = (f.len() as f64).powi(-2);
    walsh(f.iter().zip(g).map(|(a, b)| a * b * scale).collect())
}

impl Solved {
    pub fn new(size: usize, rule: Rule) -> Self {
        Solved { rule, alpha: [vec![1.0; size], vec![1.0; size]], h: vec![1.0; size] }
    }

    /// Sets h so that the probabilities of the pairs with each sum add up to 1.
    fn normalize(&mut self, transforms: &[Vec<f64>; 2]) {
        self.h = convolve(&transforms[P], &transforms[Q]).iter().map(|c| 1.0 / c).collect();
    }

    /// Moves alpha toward using each output once on average, and returns the largest move.
    fn balance(&mut self, table: &Table, transforms: &[Vec<f64>; 2]) -> f64 {
        let mut remaining = self.h.clone(); // becomes (1 - t(z)) h(z)
        for [a, b] in &table.pairs {
            remaining[a ^ b] -= self.h[a ^ b];
        }
        let remaining = walsh(remaining);
        let mut largest = 0.0;
        for side in [P, Q] {
            let demand = convolve(&remaining, &transforms[1 - side]);
            let mut next: Vec<f64> = demand.iter().map(|d| 1.0 / d).collect();
            for pair in &table.pairs {
                next[pair[side]] = 0.0;
            }
            let scale = (table.size - table.pairs.len()) as f64 / next.iter().sum::<f64>();
            for (old, new) in self.alpha[side].iter_mut().zip(next) {
                let step = (new * scale - *old).abs();
                if step > largest {
                    largest = step;
                }
                *old = new * scale;
            }
        }
        largest
    }
}

impl Weights for Solved {
    fn prepare(&mut self, table: &Table) -> f64 {
        for &[a, b] in &table.pairs {
            self.alpha[P][a] = 0.0;
            self.alpha[Q][b] = 0.0;
        }
        match self.rule {
            Rule::Uniform => return 1.0,
            Rule::SumsOnly => self.normalize(&self.alpha.clone().map(walsh)),
            Rule::Balanced(tolerance) => loop {
                let transforms = self.alpha.clone().map(walsh);
                self.normalize(&transforms);
                if self.balance(table, &transforms) < tolerance {
                    break;
                }
            },
        }
        let max = |f: &[f64]| f.iter().copied().fold(0.0, f64::max);
        let alpha = max(&self.alpha[P]).max(max(&self.alpha[Q]));
        alpha * alpha.max(max(&self.h))
    }
    fn alpha(&mut self, _: &Table, side: usize, y: usize, _: &mut Rng) -> f64 {
        self.alpha[side][y]
    }
    fn h(&mut self, _: &Table, z: usize, _: &mut Rng) -> f64 {
        self.h[z]
    }
}
