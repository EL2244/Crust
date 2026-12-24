//! The network of the paper, with words of four bits and columns of three words.
//! Position 3y + i of a state is word i of column y.

use std::array::from_fn;

/// The admissible pair of the paper's example, over F_2[x]/(x^4 + x + 1).
pub const S: [u8; 16] = [1, 8, 6, 5, 15, 7, 10, 3, 4, 12, 2, 13, 11, 14, 9, 0];
pub const M: Matrix = [[4, 8, 9], [5, 7, 4], [4, 7, 15]];

pub type Matrix = [[u8; 3]; 3];

/// The cipher works on this many states at once, with one bit of each in every operation.
pub const TEXTS: usize = 4096;
/// One word of all these states: bit b of state t is bit t % 64 of entry [b][t / 64].
pub type Sliced = [[u64; TEXTS / 64]; 4];
pub type Batch = Vec<Sliced>;

pub fn slice(word: impl Fn(usize) -> u8) -> Sliced {
    from_fn(|b| from_fn(|l| (0..64).fold(0, |z, i| z | (word(64 * l + i) as u64 >> b & 1) << i)))
}

pub fn unslice(x: &Sliced) -> Vec<u8> {
    (0..TEXTS).map(|t| (0..4).fold(0, |z, b| z | ((x[b][t / 64] >> (t % 64)) as u8 & 1) << b)).collect()
}

/// Adds the same state to every state of a batch.
pub fn add(x: &mut Batch, state: impl Fn(usize) -> u8) {
    for (u, word) in x.iter_mut().enumerate() {
        for b in (0..4).filter(|b| state(u) >> b & 1 == 1) {
            word[b].iter_mut().for_each(|bits| *bits = !*bits);
        }
    }
}

pub const fn times(x: u8, y: u8) -> u8 {
    let (mut z, mut i) = (0, 4);
    while i > 0 {
        i -= 1;
        z = (z << 1) ^ ((z >> 3) * 0x13) ^ ((y >> i & 1) * x);
    }
    z
}

/// The coefficients of S as a polynomial in the four input bits.
const POLYNOMIAL: [u8; 16] = {
    let (mut sum, mut v) = ([0; 16], 0);
    while v < 256 {
        if (v % 16) & !(v / 16) == 0 {
            sum[v / 16] ^= S[v % 16];
        }
        v += 1;
    }
    sum
};

/// Entry [i][4j + b] is what bit b of input j adds to output i of the matrix.
const IMAGES: [[u8; 12]; 3] = {
    let (mut images, mut v) = ([[0; 12]; 3], 0);
    while v < 36 {
        images[v / 12][v % 12] = times(M[v / 12][v % 12 / 4], 1 << (v % 4));
        v += 1;
    }
    images
};

/// The sum of the given words, each multiplied by one bit.
#[inline(always)]
fn combine<const K: usize>(words: [u8; K], bits: [u64; K]) -> [u64; 4] {
    let mut sum = [0; 4];
    for v in 0..K {
        for b in 0..4 {
            sum[b] ^= bits[v] * (words[v] >> b & 1) as u64;
        }
    }
    sum
}

#[inline(always)]
fn sbox(x: &Sliced, l: usize) -> [u64; 4] {
    let products = |a: u64, b: u64| [!0, a, b, a & b];
    let (low, high) = (products(x[0][l], x[1][l]), products(x[2][l], x[3][l]));
    combine(POLYNOMIAL, from_fn(|v| low[v % 4] & high[v / 4]))
}

/// The three S-boxes and the matrix of one column.
#[inline(never)]
fn column(a: &Sliced, b: &Sliced, c: &Sliced, out: &mut [Sliced; 3]) {
    for l in 0..TEXTS / 64 {
        let s = [sbox(a, l), sbox(b, l), sbox(c, l)];
        let bits = from_fn(|v| s[v / 4][v % 4]);
        let mixed = [combine(IMAGES[0], bits), combine(IMAGES[1], bits), combine(IMAGES[2], bits)];
        for v in 0..12 {
            out[v / 4][v % 4][l] = mixed[v / 4][v % 4];
        }
    }
}

/// The generator SplitMix64.
pub struct Rng(pub u64);

impl Rng {
    pub fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    }

    pub fn state(&mut self, words: usize) -> Vec<u8> {
        (0..words).map(|_| self.below(16) as u8).collect()
    }
}

/// Everything about the cipher except its key.
pub struct Network {
    pub words: usize,
    pub rounds: usize,
    /// Input j of column y reads the position wiring[3y + j].
    pub wiring: Vec<usize>,
    pub constants: Vec<Vec<u8>>,
}

impl Network {
    pub fn random(words: usize, rounds: usize, rng: &mut Rng) -> Network {
        assert!(words % 3 == 0, "the number of words must be a multiple of 3");
        let mut wiring: Vec<usize> = (0..words).collect();
        for i in (1..words).rev() {
            wiring.swap(i, rng.below(i + 1));
        }
        let constants = (0..=rounds).map(|_| rng.state(words)).collect();
        Network { words, rounds, wiring, constants }
    }

    pub fn encrypt(&self, key: &[u8], mut x: Batch) -> Batch {
        let mut next = x.clone();
        for (level, constant) in self.constants.iter().enumerate() {
            if level > 0 {
                for (reads, writes) in self.wiring.chunks(3).zip(next.chunks_mut(3)) {
                    column(&x[reads[0]], &x[reads[1]], &x[reads[2]], writes.try_into().unwrap());
                }
                std::mem::swap(&mut x, &mut next);
            }
            add(&mut x, |u| key[u] ^ constant[u]);
        }
        x
    }

    /// The number of paths from one position to each position, some rounds later.
    pub fn paths(&self, from: usize, rounds: usize) -> Vec<u64> {
        let mut count = vec![0; self.words];
        count[from] = 1;
        for _ in 0..rounds {
            let into = |reads: &[usize]| [reads.iter().map(|&u| count[u]).sum(); 3];
            count = self.wiring.chunks(3).flat_map(into).collect();
        }
        count
    }
}

pub fn arguments<const K: usize>(usage: &str) -> [usize; K] {
    let numbers: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect(usage)).collect();
    numbers.try_into().expect(usage)
}
