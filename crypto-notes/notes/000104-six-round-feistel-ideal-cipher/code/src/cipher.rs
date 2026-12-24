//! The ideal cipher: one lazily sampled random permutation of pairs of words for each key.
//! For a simulator of r > core rounds, the rounds core+1..r are uniform functions, and the
//! core simulator sees the cipher E' obtained by undoing these rounds on the output of E.
use crate::word::*;

pub struct Pair {
    pub key: u8,
    pub x: [W; 2],
    pub y: [W; 2],
    asked: u8,
}
pub struct Cipher {
    seed: u64,
    core: usize,
    rounds: usize,
    pub pairs: Vec<Pair>,
    inner: Vec<[W; 2]>,
    index: Map<u64, u32>,
    /// number of different points at which the simulator has queried the cipher
    pub sim_queries: u64,
}
impl Cipher {
    pub fn new(seed: u64, core: usize, rounds: usize) -> Cipher {
        Cipher { seed, core, rounds, pairs: vec![], inner: vec![], index: Map::default(), sim_queries: 0 }
    }
    /// The uniform function of an extra round.
    pub fn extra(&self, i: usize, k: u8, x: &W) -> W {
        Rng::at(self.seed, 0x100 + i as u64 * 256 + k as u64, &[x]).word()
    }
    fn find(&self, fwd: bool, k: u8, p: &[W; 2]) -> Option<usize> {
        let i = *self.index.get(&cipher_key(fwd, k, p[0].fp(), p[1].fp()))? as usize;
        let e = &self.pairs[i];
        assert!(e.key == k && (if fwd { &e.x } else { &e.y }) == p, "fingerprint collision");
        Some(i)
    }
    fn define(&mut self, fwd: bool, k: u8, p: [W; 2]) -> usize {
        if let Some(i) = self.find(fwd, k, &p) {
            return i;
        }
        let mut g = Rng::at(self.seed, fwd as u64 * 2 + 1 + (k as u64) * 4 + 0x10000, &[&p[0], &p[1]]);
        let a = loop {
            let a = [g.word(), g.word()];
            if self.find(!fwd, k, &a).is_none() {
                break a;
            }
        };
        let (x, y) = if fwd { (p, a) } else { (a, p) };
        let i = self.pairs.len();
        self.index.insert(cipher_key(true, k, x[0].fp(), x[1].fp()), i as u32);
        self.index.insert(cipher_key(false, k, y[0].fp(), y[1].fp()), i as u32);
        if self.rounds > self.core {
            let mut s = y;
            for j in (self.core + 1..=self.rounds).rev() {
                s = [s[1] ^ self.extra(j, k, &s[0]), s[0]]
            }
            self.inner.push(s);
        }
        self.pairs.push(Pair { key: k, x, y, asked: 0 });
        i
    }
    /// A query of the distinguisher to E.
    pub fn query(&mut self, fwd: bool, k: u8, p: [W; 2]) -> [W; 2] {
        let i = self.define(fwd, k, p);
        if fwd {
            self.pairs[i].y
        } else {
            self.pairs[i].x
        }
    }
    pub fn inner_y(&self, i: usize) -> &[W; 2] {
        if self.rounds > self.core {
            &self.inner[i]
        } else {
            &self.pairs[i].y
        }
    }
    /// A query of the simulator to E'; it costs one query to E.
    pub fn sim(&mut self, fwd: bool, k: u8, mut p: [W; 2]) -> [W; 2] {
        if !fwd {
            for j in self.core + 1..=self.rounds {
                p = [p[1], p[0] ^ self.extra(j, k, &p[1])]
            }
        }
        let i = self.define(fwd, k, p);
        let bit = 1 + fwd as u8;
        if self.pairs[i].asked & bit == 0 {
            self.pairs[i].asked |= bit;
            self.sim_queries += 1
        }
        if fwd {
            *self.inner_y(i)
        } else {
            self.pairs[i].x
        }
    }
}

/// A simulator answers round queries with the help of the cipher.
pub trait Simulator {
    fn query(&mut self, e: &mut Cipher, i: usize, k: u8, x: W) -> W;
    /// The name of the abort condition (or of an overwrite), if one has occurred.
    fn failure(&self) -> Option<&'static str>;
    /// Number of cipher entries, and then of entries of rounds 1, 2, ...
    fn sizes(&self) -> Vec<usize>;
    /// How often each rule was applied (see the simulators).
    fn stats(&self) -> [u64; 10] {
        [0; 10]
    }
}
