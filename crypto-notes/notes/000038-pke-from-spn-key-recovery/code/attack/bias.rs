//! Changes one word of the plaintext, and measures how often a ciphertext word stays the same,
//! as a function of the number P of paths between the two words. If the paths bring independent
//! nonzero differences, this probability is 1/16 + (15/16)(-1/15)^P.
//!
//!   bias WORDS ROUNDS BATCHES SEED
//!
//! Four paths can also be two that meet, part and meet again. These are far from independent,
//! since all four cancel if the first two do, and they get a row of their own.

#[allow(dead_code)]
mod cipher;
use cipher::*;

/// A batch consists of groups of 16 plaintexts, four to a machine word.
const EACH_GROUP: u64 = 0x0001_0001_0001_0001;

/// The plaintexts of a group are equal, except that word 0 takes all 16 values.
fn plaintexts(words: usize, rng: &mut Rng) -> Batch {
    let mut bits = || (rng.below(usize::MAX) as u64 & EACH_GROUP) * 0xffff;
    let mut x: Batch = (0..words).map(|_| [(); 4].map(|_| [(); TEXTS / 64].map(|_| bits()))).collect();
    x[0] = slice(|t| t as u8 & 15);
    x
}

/// The number of pairs within the groups that have the same word.
fn equal_pairs(word: &Sliced) -> u64 {
    let mut count = 0;
    for distance in 1..16 {
        for l in 0..TEXTS / 64 {
            let differ = word.iter().fold(0, |z, bits| z | (bits[l] ^ bits[l] >> distance));
            count += (!differ & ((0xffff >> distance) * EACH_GROUP)).count_ones() as u64;
        }
    }
    count
}

/// For each ciphertext word with at most four paths from word 0, whether they meet twice.
fn meet_twice(network: &Network) -> Vec<bool> {
    // For each position: the number of paths, and the nodes at which a single path met another.
    let mut state = vec![(0, vec![]); network.words];
    state[0].0 = 1;
    for round in 0..network.rounds {
        let column = |(y, reads): (usize, &[usize])| {
            let paths: u64 = reads.iter().map(|&u| state[u].0).sum();
            let mut meetings: Vec<(usize, usize)> = reads.iter().flat_map(|&u| state[u].1.clone()).collect();
            if paths == 2 && meetings.is_empty() {
                meetings.push((round, y));
            }
            meetings.truncate(2);
            vec![(paths, meetings); 3]
        };
        state = network.wiring.chunks(3).enumerate().flat_map(column).collect();
    }
    state.iter().map(|(_, meetings)| matches!(meetings[..], [a, b] if a == b)).collect()
}

fn main() {
    let [words, rounds, batches, seed] = arguments("usage: bias WORDS ROUNDS BATCHES SEED");
    let mut rng = Rng(seed as u64);
    let (mut equal, mut seen) = ([0u64; 6], [0u64; 6]);
    for _ in 0..batches {
        let network = Network::random(words, rounds, &mut rng);
        let ciphertexts = network.encrypt(&rng.state(words), plaintexts(words, &mut rng));
        let (paths, twice) = (network.paths(0, rounds), meet_twice(&network));
        for u in (0..words).filter(|&u| paths[u] <= 4) {
            let row = paths[u] as usize + twice[u] as usize;
            equal[row] += equal_pairs(&ciphertexts[u]);
            seen[row] += 1;
        }
    }
    println!("paths               words   probability - 1/16   estimate");
    for row in 1..6 {
        let pairs = seen[row] * 120 * (TEXTS / 16) as u64;
        let measured = equal[row] as f64 / pairs as f64 - 1.0 / 16.0;
        let estimate = 15.0 / 16.0 * (-1.0f64 / 15.0).powi(row as i32);
        match row {
            5 => println!("4, meeting twice  {:7}   {measured:18.2e}", seen[row]),
            _ => println!("{row:<16}  {:7}   {measured:18.2e}  {estimate:9.2e}", seen[row]),
        }
    }
}
