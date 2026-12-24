//! Recovers the whole key of a network with too few rounds, by an integral attack.
//!
//!   recover WORDS ROUNDS SEED
//!
//! A *structure* is a set of 2^12 plaintexts in which the inputs of one column take all values.
//! If at most one path leads from some output of that column to a later wire, then the S-box
//! outputs on that wire sum to zero over the structure. The attack decrypts back to such wires
//! and keeps the guesses of key words that give zero.
//!
//! The structures come from a fixed list, 15 for each column, and are encrypted when needed.
//! The attack works with the key as it would be added before the matrix: M^-1 k in each column.

mod cipher;
use cipher::*;
use std::collections::{HashMap, HashSet};

fn dot(row: [u8; 3], x: [u8; 3]) -> u8 {
    times(row[0], x[0]) ^ times(row[1], x[1]) ^ times(row[2], x[2])
}

/// The outputs of one column, weighted by the coefficients, sum to zero over every structure
/// for the column called the source.
struct Relation {
    source: usize,
    column: usize,
    coefficients: [u8; 3],
}

struct Attack<'a> {
    network: &'a Network,
    oracle: &'a dyn Fn(Batch) -> Batch,
    /// The inverse of the wiring.
    reader: Vec<usize>,
    s_inverse: [u8; 16],
    m_inverse: Matrix,
    key: Vec<Option<u8>>,
    structures: HashSet<(usize, usize)>,
}

impl<'a> Attack<'a> {
    fn new(network: &'a Network, oracle: &'a dyn Fn(Batch) -> Batch) -> Self {
        let mut reader = vec![0; network.words];
        (0..network.words).for_each(|q| reader[network.wiring[q]] = q);
        let mut s_inverse = [0; 16];
        (0..16).for_each(|x| s_inverse[S[x] as usize] = x as u8);
        let m_inverse = [0, 1, 2].map(|j| {
            let mut rows = (0..4096).map(|v| [v & 15, (v >> 4) & 15, v >> 8].map(|x| x as u8));
            rows.find(|&row| (0..3).all(|i| dot(row, M.map(|m| m[i])) == (i == j) as u8)).unwrap()
        });
        let (key, structures) = (vec![None; network.words], HashSet::new());
        Attack { network, oracle, reader, s_inverse, m_inverse, key, structures }
    }

    /// The ciphertexts of a structure. Its plaintexts depend only on the source and the number.
    fn structure(&mut self, source: usize, number: usize) -> Batch {
        self.structures.insert((source, number));
        let base = Rng(!((source << 8 | number) as u64)).state(self.network.words);
        let mut x = vec![slice(|_| 0); base.len()];
        for j in 0..3 {
            x[self.network.wiring[3 * source + j]] = slice(|t| (t >> (4 * j)) as u8 & 15);
        }
        add(&mut x, |u| base[u]);
        (self.oracle)(x)
    }

    /// The relations among the wires at one level. They depend only on the wiring.
    fn relations(&self, level: usize) -> Vec<Relation> {
        let (mut found, mut seen) = (vec![], HashSet::new());
        for source in 0..self.network.words / 3 {
            let paths = [0, 1, 2].map(|i| self.network.paths(3 * source + i, level - 2));
            for (column, reads) in self.network.wiring.chunks(3).enumerate() {
                let balanced = (0..3).filter(|&j| paths.iter().any(|p| p[reads[j]] <= 1));
                let mut rows: Vec<[u8; 3]> = balanced.map(|j| self.m_inverse[j]).collect();
                // Two relations for one column combine into relations with only two terms.
                if let [a, b, ..] = rows[..] {
                    let cancel = |i: usize| [0, 1, 2].map(|l| times(a[l], b[i]) ^ times(b[l], a[i]));
                    rows.extend([0, 1, 2].map(cancel));
                }
                rows.retain(|&row| seen.insert((column, row)));
                found.extend(rows.iter().map(|&coefficients| Relation { source, column, coefficients }));
            }
        }
        found
    }

    /// The key words that are needed to decrypt back to a wire.
    fn needs(&self, level: usize, u: usize) -> Vec<usize> {
        if level == self.network.rounds {
            return vec![];
        }
        let q = self.reader[u];
        let later = (0..3).flat_map(|i| self.needs(level + 1, q - q % 3 + i));
        std::iter::once(q).chain(later).collect()
    }

    fn unknown(&self, level: usize, u: usize) -> Vec<usize> {
        self.needs(level, u).into_iter().filter(|&q| self.key[q].is_none()).collect()
    }

    /// The S-box outputs on a wire, each still added to the one key word that follows them.
    fn unmix(&self, level: usize, u: usize, key: &[u8], ciphertexts: &Batch) -> Vec<u8> {
        let q = self.reader[u];
        let mut sum = vec![0; TEXTS];
        for i in 0..3 {
            let v = q - q % 3 + i;
            let constant = self.network.constants[level + 1][v];
            let term: Vec<u8> = (0..16).map(|x| times(self.m_inverse[q % 3][i], x ^ constant)).collect();
            let values = self.decrypt(level + 1, v, key, ciphertexts);
            sum.iter_mut().zip(values).for_each(|(s, x)| *s ^= term[x as usize]);
        }
        sum
    }

    /// The values of a wire.
    fn decrypt(&self, level: usize, u: usize, key: &[u8], ciphertexts: &Batch) -> Vec<u8> {
        if level == self.network.rounds {
            return unslice(&ciphertexts[u]);
        }
        let undo = |x: &u8| self.s_inverse[(x ^ key[self.reader[u]]) as usize];
        self.unmix(level, u, key, ciphertexts).iter().map(undo).collect()
    }

    fn candidates(&self, q: usize) -> std::ops::Range<usize> {
        self.key[q].map_or(0..16, |k| k as usize..k as usize + 1)
    }

    /// A wire two rounds from the end needs four key words. For each guess of them, this lists the
    /// weighted sums of the wire over the structures, four bits for each, by partial sums.
    fn sums(&self, u: usize, weight: u8, structures: &[Batch]) -> Vec<(u64, [usize; 4])> {
        let rounds = self.network.rounds;
        let q = self.needs(rounds - 2, u);
        let wires = [0, 1, 2].map(|i| q[0] - q[0] % 3 + i);
        let term = [0, 1, 2].map(|i| {
            let constant = self.network.constants[rounds - 1][wires[i]];
            self.s_inverse.map(|x| times(self.m_inverse[q[0] % 3][i], x ^ constant) as usize)
        });
        let last = self.s_inverse.map(|x| times(weight, x));
        let mut list: Vec<(u64, [usize; 4])> = vec![];
        for ciphertexts in structures {
            let [a, b, c] = wires.map(|v| self.unmix(rounds - 1, v, &[], ciphertexts));
            // Only the parity of the number of texts with each value matters.
            let mut three = [0u16; 256];
            (0..TEXTS).for_each(|t| three[(a[t] | b[t] << 4) as usize] ^= 1 << c[t]);
            let mut entry = 0;
            for k1 in self.candidates(q[1]) {
                for k2 in self.candidates(q[2]) {
                    let mut two = [0u16; 16];
                    (0..256).for_each(|v| two[term[0][(v & 15) ^ k1] ^ term[1][(v >> 4) ^ k2]] ^= three[v]);
                    for k3 in self.candidates(q[3]) {
                        let mut one = [0u8; 16];
                        for (z, x) in (0..256).map(|v| (v >> 4, v & 15)) {
                            one[z ^ term[2][x ^ k3]] ^= (two[z] >> x) as u8 & 1;
                        }
                        for k0 in self.candidates(q[0]) {
                            if entry == list.len() {
                                list.push((0, [k0, k1, k2, k3]));
                            }
                            let sum = (0..16).fold(0, |s, x| s ^ (one[x] * last[x ^ k0]));
                            list[entry].0 = list[entry].0 << 4 | sum as u64;
                            entry += 1;
                        }
                    }
                }
            }
        }
        list
    }

    /// Records each key word on which all surviving guesses agree. The true key always survives.
    fn record(&mut self, words: &[usize], survivors: &[Vec<usize>]) {
        for (i, &q) in words.iter().enumerate() {
            if survivors.iter().all(|s| s[i] == survivors[0][i]) {
                self.key[q] = Some(survivors[0][i] as u8);
            }
        }
    }

    /// The terms of a relation two rounds from the end, as (unknown words, position, coefficient).
    fn terms(&self, relation: &Relation) -> Vec<(usize, usize, u8)> {
        let level = self.network.rounds - 2;
        let wires = (3 * relation.column..).zip(relation.coefficients).filter(|&(_, c)| c != 0);
        let mut terms: Vec<_> = wires.map(|(u, c)| (self.unknown(level, u).len(), u, c)).collect();
        terms.sort();
        terms
    }

    /// The main stage solves each relation two rounds from the end by meeting in the middle.
    /// It takes the cheapest first, since each word that is found makes others cheaper.
    fn meet(&mut self) {
        let level = self.network.rounds - 2;
        let mut relations = self.relations(level);
        while !relations.is_empty() {
            relations.sort_by_cached_key(|relation| {
                let unknown: Vec<usize> = self.terms(relation).iter().map(|t| t.0).collect();
                let (&most, rest) = unknown.split_last().unwrap();
                std::cmp::Reverse(most.max(rest.iter().sum()))
            });
            let relation = relations.pop().unwrap();
            let terms = self.terms(&relation);
            let unknown: usize = terms.iter().map(|t| t.0).sum();
            if unknown == 0 {
                continue;
            }
            let structures: Vec<Batch> = (0..unknown + 3).map(|i| self.structure(relation.source, i)).collect();
            let mut lists: Vec<_> = terms.iter().map(|&(_, u, c)| self.sums(u, c, &structures)).collect();
            if lists.len() == 2 {
                lists.insert(0, vec![(0, [0; 4])]);
            }
            let mut table: HashMap<u64, Vec<[usize; 4]>> = HashMap::new();
            let mut filter = vec![0u64; 1 << 17];
            let slot = |sum: u64| ((sum >> 6) as usize % (1 << 17), 1 << (sum % 64));
            for &(sum, guess) in &lists[2] {
                table.entry(sum).or_default().push(guess);
                filter[slot(sum).0] |= slot(sum).1;
            }
            let mut survivors = vec![];
            for &(a, first) in &lists[0] {
                for &(b, second) in lists[1].iter().filter(|(b, _)| filter[slot(a ^ b).0] & slot(a ^ b).1 != 0) {
                    for &third in table.get(&(a ^ b)).into_iter().flatten() {
                        survivors.push([first, second, third][3 - terms.len()..].concat());
                    }
                }
            }
            let words: Vec<usize> = terms.iter().flat_map(|t| self.needs(level, t.1)).collect();
            self.record(&words, &survivors);
        }
    }

    /// The last few words come from relations one round earlier, which are plentiful. Such a
    /// relation is used when each of its terms needs at most one unknown word.
    fn finish(&mut self) {
        let level = self.network.rounds - 3;
        let mut relations = self.relations(level);
        let wires = |relation: &Relation| [0, 1, 2].map(|i| 3 * relation.column + i);
        loop {
            let most = |relation: &Relation| wires(relation).iter().map(|&u| self.unknown(level, u).len()).max();
            let Some(index) = relations.iter().position(|relation| most(relation) == Some(1)) else { return };
            let relation = relations.swap_remove(index);
            let wires = wires(&relation);
            let words = wires.map(|u| self.unknown(level, u).pop().unwrap_or(self.reader[u]));
            let mut survivors: Vec<Vec<usize>> = (0..4096).map(|v| vec![v & 15, (v >> 4) & 15, v >> 8]).collect();
            survivors.retain(|guess| (0..3).all(|i| self.candidates(words[i]).contains(&guess[i])));
            for number in 0..6 {
                let ciphertexts = self.structure(relation.source, number);
                let mut sums = [[0; 16]; 3];
                for i in 0..3 {
                    let mut key: Vec<u8> = self.key.iter().map(|k| k.unwrap_or(0)).collect();
                    for k in self.candidates(words[i]) {
                        key[words[i]] = k as u8;
                        sums[i][k] = self.decrypt(level, wires[i], &key, &ciphertexts).iter().fold(0, |s, x| s ^ x);
                    }
                }
                survivors.retain(|guess| dot(relation.coefficients, [0, 1, 2].map(|i| sums[i][guess[i]])) == 0);
            }
            self.record(&words, &survivors);
        }
    }
}

fn main() {
    let [words, rounds, seed] = arguments("usage: recover WORDS ROUNDS SEED");
    assert!(rounds >= 5, "the attack is written for at least five rounds");
    let mut rng = Rng(seed as u64);
    let network = Network::random(words, rounds, &mut rng);
    let key = rng.state(words);
    let oracle = |plaintexts| network.encrypt(&key, plaintexts);

    let mut attack = Attack::new(&network, &oracle);
    attack.meet();
    attack.finish();

    let mixed = |k: &[Option<u8>]| M.map(|row| Some(dot(row, [k[0]?, k[1]?, k[2]?])));
    let right = attack.key.chunks(3).flat_map(mixed).zip(&key).filter(|&(a, &b)| a == Some(b)).count();
    let texts = attack.structures.len() * TEXTS;
    println!("{words} words, {rounds} rounds, seed {seed}: {right} key words recovered from {texts} plaintexts");
}
