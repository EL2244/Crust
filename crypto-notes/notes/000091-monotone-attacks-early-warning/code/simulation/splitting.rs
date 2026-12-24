//! The splitting test for iterations of 2^40.5 steps, run on simulated decoders.

const G: f64 = 40.5;
const TREES: usize = 474_000;
const MARKS_TO_WARN: usize = 2;
const ERRORS: [usize; 8] = [45, 49, 54, 62, 73, 82, 87, 101];
const CHILDREN: [usize; 8] = [1, 6, 7, 12, 18, 15, 7, 57];
const NONE: usize = usize::MAX;
const THRESHOLDS: [usize; 8] = [NONE, NONE, NONE, NONE, 817, 118, 27, 0];

/// What the test needs from a decoder.
trait Decoder {
    type Error: Clone;
    /// Draws a new matrix and new coins.
    fn restart(&mut self);
    fn random_error(&mut self) -> Self::Error;
    /// Whether one iteration, with the current matrix and coins, finds the sum of these errors from its syndrome.
    fn solves(&self, errors: &[Self::Error]) -> bool;
}

fn warns<D: Decoder>(decoder: &mut D) -> bool {
    let budget = (60.0 - G).exp2() as usize - TREES;
    let (mut calls, mut marked) = (0, 0);
    let mut node = Vec::new();
    for _ in 0..TREES {
        decoder.restart();
        let mut parents = vec![Vec::new()];
        for depth in 0..ERRORS.len() {
            if depth > 0 {
                calls += parents.len() * CHILDREN[depth];
                if calls > budget {
                    return true;
                }
            }
            let mut solved = Vec::new();
            for parent in &parents {
                for _ in 0..CHILDREN[depth] {
                    node.clone_from(parent);
                    node.resize_with(ERRORS[depth], || decoder.random_error());
                    if decoder.solves(&node) {
                        solved.push(node.clone());
                    }
                }
            }
            if solved.len() > THRESHOLDS[depth] {
                marked += 1;
                break;
            }
            if solved.is_empty() {
                break;
            }
            parents = solved;
        }
        if marked >= MARKS_TO_WARN {
            return true;
        }
    }
    false
}

/// Succeeds if every error falls in a set of `size` of the 2^16 positions. The errors are uniform, so the set may as
/// well be the first positions. This decoder ignores the matrix and the values, so an error is only a position.
struct Simulated {
    size: u16,
    state: u64,
}

impl Decoder for Simulated {
    type Error = u16;

    fn restart(&mut self) {}

    /// SplitMix64.
    fn random_error(&mut self) -> u16 {
        self.state = self.state.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.state ^ (self.state >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        (z ^ (z >> 31)) as u16
    }

    fn solves(&self, errors: &[u16]) -> bool {
        errors.iter().all(|&position| position < self.size)
    }
}

fn main() {
    const RUNS: usize = 100;
    let mut decoder = Simulated { size: 0, state: 1 };
    println!("work factor   survives an error   warnings");
    for c in [162.0, 178.0, 190.0, 200.0, 220.0, G + 384.0] {
        let density = (-(c - G) / 384.0).exp2();
        decoder.size = (density * 65536.0).round() as u16;
        let warnings = (0..RUNS).filter(|_| warns(&mut decoder)).count();
        println!("2^{c:<11} {density:<19.3} {warnings} of {RUNS}");
    }
}
