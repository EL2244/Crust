//! The attack with lists on small instances: 10 hidden rows among 157 rows of 64 bits.
//! It compares the fraction of tries that succeed with the formula of estimates.py.
//!
//!     rustc --edition 2021 -O small.rs && ./small

use std::collections::HashMap;

const ROWS: usize = 157;
const HIDDEN: usize = 10;
const R2: usize = 11; // label bits that all sets in the pool have in common
const R1: usize = 17; // label bits that are zero in the list
const LABEL: usize = 34;
const PICKED: usize = 64 - LABEL - 1;
const OUTSIDE: usize = ROWS - PICKED; // 128, so a set of these rows is a u128
const TRIES: usize = 4000;

/// The generator SplitMix64.
struct Random(u64);

impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
        z ^ z >> 31
    }

    fn shuffle(&mut self, rows: &mut [u64]) {
        for i in 1..rows.len() {
            rows.swap(i, self.word() as usize % (i + 1));
        }
    }
}

/// The first bits of the label of a vector, in the basis that `eliminate` chooses.
fn label(vector: u64, bits: usize) -> u64 {
    vector >> (PICKED + 1) & ((1 << bits) - 1)
}

/// Changes the basis so that the picked rows and the given sum are the first unit vectors,
/// and returns the other rows.
fn eliminate(rows: &[u64], sum: u64) -> Option<Vec<u64>> {
    let mut all = [&rows[..PICKED], &[sum], &rows[PICKED..]].concat();
    for i in 0..=PICKED {
        let pivot = (i..64).find(|b| all[i] >> b & 1 == 1)?;
        for x in &mut all {
            let differ = (*x >> i ^ *x >> pivot) & 1;
            *x ^= differ << i ^ differ << pivot;
        }
        let rest = all[i] ^ 1 << i;
        for x in &mut all {
            *x ^= (*x >> i & 1) * rest;
        }
    }
    Some(all.split_off(PICKED + 1))
}

/// One try. Returns whether it found HIDDEN rows with the given sum.
fn attempt(rows: &[u64], sum: u64, prefix: u64) -> bool {
    let Some(row) = eliminate(rows, sum) else { return false };

    // The pool: sets of four rows whose labels begin with `prefix`.
    let mut pairs = vec![vec![]; 1 << R2];
    let mut pool = vec![];
    for c in 0..OUTSIDE {
        for d in c + 1..OUTSIDE {
            let upper = row[c] ^ row[d];
            for &(set, lower) in &pairs[(label(upper, R2) ^ prefix) as usize] {
                pool.push((set | 1u128 << c | 1 << d, lower ^ upper));
            }
        }
        for a in 0..c {
            let lower: u64 = row[a] ^ row[c];
            pairs[label(lower, R2) as usize].push((1u128 << a | 1 << c, lower));
        }
    }

    // The list: differences of two sets from the pool that share a row and R1 bits of the label.
    let mut filed: Vec<(u64, u32, u128, u64)> = vec![];
    for (set, vector) in pool {
        let mut left: u128 = set;
        while left != 0 {
            filed.push((label(vector, R1), left.trailing_zeros(), set, vector));
            left &= left - 1;
        }
    }
    filed.sort_unstable();
    let mut list: HashMap<u64, Vec<(u128, u64)>> = HashMap::new();
    for group in filed.chunk_by(|x, y| (x.0, x.1) == (y.0, y.1)) {
        for (i, x) in group.iter().enumerate() {
            for y in &group[..i] {
                let (set, vector) = (x.2 ^ y.2, x.3 ^ y.3);
                let same_label = list.entry(label(vector, LABEL)).or_default();
                for &(other_set, other_vector) in same_label.iter() {
                    // The difference has to be the given sum plus a few picked rows.
                    let difference = vector ^ other_vector;
                    let weight = (set ^ other_set).count_ones() + difference.count_ones();
                    if difference >> PICKED == 1 && weight as usize == HIDDEN + 1 {
                        return true;
                    }
                }
                same_label.push((set, vector));
            }
        }
    }
    false
}

fn choose(n: usize, k: usize) -> f64 {
    (0..k).map(|i| (n - i) as f64 / (i + 1) as f64).product()
}

fn predicted() -> f64 {
    let hit = |mean: f64| 1.0 - (-mean).exp();
    let made = hit(choose(6, 3) / 2.0 * (OUTSIDE - 6) as f64 / (1 << R2) as f64);
    let term = |p: usize| {
        let pairs = choose(p, p / 2) / 2.0 * choose(OUTSIDE - p, 6 - p / 2);
        let split = choose(OUTSIDE, p) * choose(PICKED, HIDDEN - p) / choose(ROWS, HIDDEN);
        split * hit(pairs / (1 << R1) as f64 * made * made)
    };
    (2..=HIDDEN).step_by(2).map(term).sum()
}

fn main() {
    let mut random = Random(1);
    let mut solved = 0;
    for _ in 0..TRIES {
        let mut rows: Vec<u64> = (0..ROWS).map(|_| random.word()).collect();
        let sum = rows[..HIDDEN].iter().fold(0, |s, x| s ^ x);
        random.shuffle(&mut rows);
        solved += attempt(&rows, sum, random.word() % (1 << R2)) as usize;
    }
    println!("{solved} of {TRIES} tries succeeded; the formula predicts {:.0}", predicted() * TRIES as f64);
}
