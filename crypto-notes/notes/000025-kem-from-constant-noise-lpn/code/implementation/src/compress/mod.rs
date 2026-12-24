//! Compress and Expand: adding noise to a matrix in such a way that the result is short.
//!
//! The noise is sampled along a tree of polar transforms. A bias is stored as an integer t that
//! stands for t/64. A word with l positions is an array of l/64 machine words.

pub mod band;

use crate::secret::Secret;
use crate::shake::{word_at, write_bytes, Pieces, SHAKE128, SHAKE256};
use band::Band;
use std::arch::x86_64::_mm512_mulhi_epu16;
use std::hint::black_box;
use std::simd::{prelude::*, ToBytes};

const DOMAIN_OFFSETS: u64 = 2;
const DOMAIN_COINS: u64 = 5;
const DOMAIN_BETA: u64 = 8;

/// The bias 7/8 of a noise bit.
const ROOT_BIAS: i8 = 56;

#[derive(Clone, Copy)]
enum Node {
    Inner,
    Plain,
    Coded { slope: usize },
}

type Nodes<'a> = std::slice::Iter<'a, Node>;

pub struct Tree {
    /// In preorder.
    nodes: Vec<Node>,
    /// The number of positions of the root.
    positions: usize,
    /// The number of bits of beta that the band matrices use.
    beta_len: usize,
    /// The number of bytes of a compressed string.
    pub compressed_len: usize,
}

impl Tree {
    pub fn new(positions: usize, file: &[u8]) -> Self {
        let parse = |bytes: &[u8]| match u32::from_le_bytes(bytes.try_into().unwrap()) {
            0 => Node::Inner,
            1 => Node::Plain,
            number => Node::Coded { slope: number as usize - 2 },
        };
        let nodes: Vec<Node> = file.chunks(4).map(parse).collect();

        let (mut beta_len, mut compressed_len) = (0, 0);
        let mut pending = vec![positions];
        for &node in &nodes {
            let len = pending.pop().unwrap();
            match node {
                Node::Inner => pending.extend([len / 2, len / 2]),
                Node::Plain => compressed_len += len / 8,
                Node::Coded { slope } => {
                    let columns = Band { beta: &[], slope, rows: len }.columns();
                    compressed_len += columns / 8;
                    beta_len = beta_len.max(len + columns);
                }
            }
        }
        Self { nodes, positions, beta_len, compressed_len }
    }

    /// The sequence beta, with spare bits so that whole vectors can be loaded near its end.
    fn beta(&self, sigma: &[u64]) -> Vec<u8> {
        let mut stream = Pieces::new(SHAKE128, sigma, DOMAIN_BETA);
        let pieces = self.beta_len.div_ceil(512) + 2;
        (0..pieces).flat_map(|_| stream.piece().to_le_bytes().to_array()).collect()
    }

    /// Writes the compressed string for the matrix Z to `y`, and leaves the noise in place of Z.
    /// Returns whether it aborted. It runs to the end in either case.
    pub fn compress(&self, sigma: &[u64], sigma_rnd: &[u64], z: &mut [u64], y: &mut [u8]) -> bool {
        let mut compressor = Compressor {
            nodes: self.nodes.iter(),
            beta: &self.beta(sigma),
            offsets: Pieces::new(SHAKE128, sigma, DOMAIN_OFFSETS),
            coins: Pieces::new(SHAKE256, sigma_rnd, DOMAIN_COINS),
            registers: Registers::empty(),
            unwritten: y,
            aborted: 0,
        };
        compressor.visit(z, Biases::Root, &mut Secret::zeros(self.positions));
        compressor.aborted != 0
    }

    /// The matrix that a compressed string stands for. Everything here is public.
    pub fn expand(&self, sigma: &[u64], y: &[u8]) -> Vec<u64> {
        let mut matrix = vec![0; self.positions / 64];
        let mut expander = Expander {
            nodes: self.nodes.iter(),
            beta: &self.beta(sigma),
            offsets: Pieces::new(SHAKE128, sigma, DOMAIN_OFFSETS),
            unread: y,
        };
        expander.visit(&mut matrix);
        matrix
    }
}

fn add(sum: &mut [u64], word: &[u64]) {
    for (a, b) in sum.iter_mut().zip(word) {
        *a ^= b;
    }
}

// ---- Expand

struct Expander<'a> {
    nodes: Nodes<'a>,
    beta: &'a [u8],
    offsets: Pieces<'a>,
    unread: &'a [u8],
}

impl Expander<'_> {
    fn visit(&mut self, word: &mut [u64]) {
        match *self.nodes.next().unwrap() {
            Node::Inner => {
                let (left, right) = word.split_at_mut(word.len() / 2);
                self.visit(left);
                self.visit(right);
                add(left, right);
            }
            Node::Plain => {
                let part = self.unread.split_off(..8 * word.len()).unwrap();
                for (j, bits) in word.iter_mut().enumerate() {
                    *bits = word_at(part, 8 * j);
                }
            }
            Node::Coded { slope } => {
                let band = Band { beta: self.beta, slope, rows: 64 * word.len() };
                let part = self.unread.split_off(..band.columns() / 8).unwrap();
                self.offsets.read(word);
                band.add_product(part, word);
            }
        }
    }
}

// ---- Compress

/// The scaled biases of a node. Those of the root are all equal, and are not stored.
#[derive(Clone, Copy)]
enum Biases<'a> {
    Root,
    Stored(&'a [i8]),
}

impl Biases<'_> {
    #[inline(always)]
    fn load<const N: usize>(self, first: usize) -> Simd<i8, N> {
        match self {
            Biases::Root => Simd::splat(ROOT_BIAS),
            Biases::Stored(biases) => Simd::from_slice(&biases[first..]),
        }
    }
}

/// Negates the lanes in which `sign` is all ones.
#[inline(always)]
fn negate_where(sign: i16x32, x: i16x32) -> i16x32 {
    (x ^ sign) - sign
}

/// The bias of the sum of two bits: t t' / 64, rounded at random.
#[inline(always)]
fn left_bias(t: i16x32, t2: i16x32, coins: u8x32) -> i8x32 {
    let product = t * t2;
    let size = (product.abs() + (coins.cast() & i16x32::splat(63))) >> 6;
    negate_where(product >> 15, size).cast()
}

/// The bias of the second bit, given the sum: 4096 (v + t') / b, rounded by a digit below b.
#[inline(always)]
fn right_bias(v_plus_t2: i16x32, b: u16x32, digit: u16x32) -> i8x32 {
    let at_least_b = |x: u16x32| x.simd_ge(b).to_simd().cast::<u16>() & u16x32::splat(1);
    // Long division. The quotient has seven bits, so the first five shifts need no subtraction.
    let mut remainder = v_plus_t2.abs().cast::<u16>() << 5;
    let mut quotient = u16x32::splat(0);
    for _ in 0..7 {
        remainder += remainder;
        quotient += quotient + at_least_b(remainder);
        remainder = remainder.simd_min(remainder - b);
    }
    // The result can exceed 64 only after an abort.
    let size = (quotient + at_least_b(remainder + digit)).simd_min(u16x32::splat(64));
    negate_where(v_plus_t2 >> 15, size.cast()).cast()
}

/// The 32 registers of 416 bits from which the digits are drawn, one in each lane.
struct Registers {
    limbs: [u16x32; 26],
    draws: usize,
}

impl Registers {
    const DRAWS_PER_FILLING: usize = 16;

    fn empty() -> Self {
        Self { limbs: Default::default(), draws: Self::DRAWS_PER_FILLING }
    }

    /// A digit below `bound` from each register: multiply by the bound, and take what overflows.
    #[inline(always)]
    fn draw(&mut self, coins: &mut Pieces, bound: u16x32) -> u16x32 {
        if self.draws == Self::DRAWS_PER_FILLING {
            for limb in &mut self.limbs {
                *limb = u16x32::from_le_bytes(coins.piece().to_le_bytes());
            }
            self.draws = 0;
        }
        let mut carry = u16x32::splat(0);
        for limb in &mut self.limbs[self.draws..] {
            let low = *limb * bound;
            // SAFETY: the crate is compiled only for processors with AVX-512.
            let high = u16x32::from(unsafe { _mm512_mulhi_epu16((*limb).into(), bound.into()) });
            *limb = low + carry;
            carry = high - limb.simd_lt(low).to_simd().cast();
        }
        self.draws += 1;
        carry
    }
}

struct Compressor<'a> {
    nodes: Nodes<'a>,
    beta: &'a [u8],
    offsets: Pieces<'a>,
    coins: Pieces<'a>,
    registers: Registers,
    unwritten: &'a mut [u8],
    /// Nonzero once some leaf has had dependent rows.
    aborted: u64,
}

impl Compressor<'_> {
    /// Visits the next node. It is given the node's word of Z, and leaves its word of the noise.
    /// The biases of the nodes below it go in `scratch`.
    fn visit(&mut self, word: &mut [u64], biases: Biases, scratch: &mut [i8]) {
        match *self.nodes.next().unwrap() {
            Node::Inner => self.inner_node(word, biases, scratch),
            Node::Plain => self.plain_leaf(word, biases),
            Node::Coded { slope } => self.coded_leaf(word, biases, slope),
        }
    }

    fn inner_node(&mut self, word: &mut [u64], biases: Biases, scratch: &mut [i8]) {
        let half = 32 * word.len();
        let (left, right) = word.split_at_mut(half / 64);
        let (child_biases, scratch) = scratch.split_at_mut(half);
        let pair = |i: usize| (biases.load(i).cast::<i16>(), biases.load(half + i).cast::<i16>());

        add(left, right);
        for first in (0..half).step_by(64) {
            let coins = self.coins.piece().to_le_bytes();
            for offset in [0, 32] {
                let (t, t2) = pair(first + offset);
                let bias = left_bias(t, t2, u8x32::from_slice(&coins[offset..]));
                bias.copy_to_slice(&mut child_biases[first + offset..]);
            }
        }
        self.visit(left, Biases::Stored(child_biases), scratch);

        for i in (0..half).step_by(32) {
            let u = black_box(mask16x32::from_bitmask(left[i / 64] >> (i % 64)).to_simd());
            let (t, t2) = pair(i);
            let v = negate_where(u, t);
            let b = (i16x32::splat(4096) + v * t2).cast();
            let digit = self.registers.draw(&mut self.coins, b);
            right_bias(v + t2, b, digit).copy_to_slice(&mut child_biases[i..]);
        }
        self.visit(right, Biases::Stored(child_biases), scratch);
        add(left, right);
    }

    /// The next 64 bytes of the coins, modulo a power of two.
    #[inline(always)]
    fn coins_modulo(&mut self, modulus: u8) -> i8x64 {
        (self.coins.piece().to_le_bytes() & u8x64::splat(modulus - 1)).cast()
    }

    fn plain_leaf(&mut self, word: &mut [u64], biases: Biases) {
        let part = self.unwritten.split_off_mut(..8 * word.len()).unwrap();
        for (j, bits) in word.iter_mut().enumerate() {
            let centred = self.coins_modulo(128) - i8x64::splat(64);
            let noise = centred.simd_lt(-biases.load(64 * j)).to_bitmask();
            write_bytes(&[*bits ^ noise], &mut part[8 * j..]);
            *bits = noise;
        }
    }

    fn coded_leaf(&mut self, word: &mut [u64], biases: Biases, slope: usize) {
        let band = Band { beta: self.beta, slope, rows: 64 * word.len() };
        let mut offset = vec![0; word.len()];
        self.offsets.read(&mut offset);
        add(word, &offset);

        // At a forced position, G z has to equal Z + offset + the forced value.
        let mut forced = Secret::zeros(word.len());
        let mut targets = Secret::zeros(word.len());
        for j in 0..word.len() {
            let t: i8x64 = biases.load(64 * j);
            forced[j] = self.coins_modulo(64).simd_lt(t.abs()).to_bitmask();
            targets[j] = word[j] ^ t.is_negative().to_bitmask();
        }
        let mut free_bits = Secret::zeros(band.columns().div_ceil(64));
        self.coins.read(&mut free_bits);

        let part = self.unwritten.split_off_mut(..band.columns() / 8).unwrap();
        self.aborted |= band.solve(&forced, &targets, &free_bits, part);
        band.add_product(part, word);
    }
}
