//! SHAKE128 and SHAKE256, eight calls at a time.
//!
//! Every hash input of the scheme is a whole number of little-endian 64-bit words, and all but
//! the public key fit in one block. A vector holds the same word of eight different calls.

use std::array::from_fn;
use std::simd::prelude::*;

/// The rates, in words.
pub const SHAKE128: usize = 21;
pub const SHAKE256: usize = 17;

/// Eight Keccak states. After a permutation, the first `rate` words are a hash block.
pub type State = [u64x8; 25];

#[rustfmt::skip]
const ROUND_CONSTANTS: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

#[rustfmt::skip]
const ROTATIONS: [u64; 25] = [
     0,  1, 62, 28, 27,
    36, 44,  6, 55, 20,
     3, 10, 43, 25, 39,
    41, 45, 15, 21,  8,
    18,  2, 61, 56, 14,
];

/// A loop over 0..5, written out so that the state stays in registers.
macro_rules! five {
    ($i:ident, $body:block) => { five!($i, $body, 0 1 2 3 4) };
    ($i:ident, $body:block, $($value:literal)*) => { $({ let $i: usize = $value; $body })* };
}

pub fn permute(state: &mut State) {
    let rotate = |v: u64x8, r: u64| if r == 0 { v } else { (v << r) | (v >> (64 - r)) };
    let mut a = *state;
    for constant in ROUND_CONSTANTS {
        let mut c = [u64x8::splat(0); 5];
        let mut b = [u64x8::splat(0); 25];
        five!(x, { c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] });
        five!(x, {
            let d = c[(x + 4) % 5] ^ rotate(c[(x + 1) % 5], 1);
            five!(y, {
                b[y + 5 * ((2 * x + 3 * y) % 5)] = rotate(a[x + 5 * y] ^ d, ROTATIONS[x + 5 * y]);
            });
        });
        five!(y, {
            five!(x, {
                a[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
            });
        });
        a[0] ^= u64x8::splat(constant);
    }
    *state = a;
}

/// The first hash blocks of eight inputs: the words `shared`, followed by each call's `own`.
pub fn first_blocks(rate: usize, shared: &[u64], own: &[u64x8]) -> State {
    let mut state = [u64x8::splat(0); 25];
    for (word, &value) in state.iter_mut().zip(shared) {
        *word = u64x8::splat(value);
    }
    let len = shared.len() + own.len();
    state[shared.len()..len].copy_from_slice(own);
    state[len] = u64x8::splat(0x1f);
    state[rate - 1] ^= u64x8::splat(1 << 63);
    permute(&mut state);
    state
}

/// The first N words of SHAKE256, for eight inputs given as for `first_blocks`.
pub fn shake256_x8<const N: usize>(shared: &[u64], own: &[u64x8]) -> [u64x8; N] {
    let mut state = first_blocks(SHAKE256, shared, own);
    from_fn(|i| {
        if i > 0 && i % SHAKE256 == 0 {
            permute(&mut state);
        }
        state[i % SHAKE256]
    })
}

/// The first N words of SHAKE256, for one input of less than a block.
pub fn shake256<const N: usize>(input: &[u64]) -> [u64; N] {
    shake256_x8(input, &[]).map(|word| word[0])
}

/// The first 32 bytes of SHAKE256, for an input of any length.
pub fn digest(input: &[u8]) -> [u64; 4] {
    let blocks = input.chunks_exact(8 * SHAKE256);
    let rest = blocks.remainder();
    let mut last = [0; 8 * SHAKE256];
    last[..rest.len()].copy_from_slice(rest);
    last[rest.len()] = 0x1f;
    last[8 * SHAKE256 - 1] |= 0x80;

    let mut state = [u64x8::splat(0); 25];
    for block in blocks.chain([&last[..]]) {
        for (word, value) in state.iter_mut().zip(to_words::<SHAKE256>(block)) {
            *word ^= u64x8::splat(value);
        }
        permute(&mut state);
    }
    from_fn(|i| state[i][0])
}

/// A stream of 64-byte pieces, as the compression reads them. A piece is one word from each of
/// eight consecutive calls on seed || domain || index.
pub struct Pieces<'a> {
    rate: usize,
    seed: &'a [u64],
    domain: u64,
    index: usize,
    blocks: State,
    used: usize,
}

impl<'a> Pieces<'a> {
    pub fn new(rate: usize, seed: &'a [u64], domain: u64) -> Self {
        Self { rate, seed, domain, index: 0, blocks: State::default(), used: rate }
    }

    #[inline(always)]
    pub fn piece(&mut self) -> u64x8 {
        if self.used == self.rate {
            let own = [u64x8::splat(self.domain), eight_from(self.index)];
            self.blocks = first_blocks(self.rate, self.seed, &own);
            self.index += 8;
            self.used = 0;
        }
        self.used += 1;
        self.blocks[self.used - 1]
    }

    /// Fills `words`, and discards the rest of the last piece.
    pub fn read(&mut self, words: &mut [u64]) {
        for chunk in words.chunks_mut(8) {
            chunk.copy_from_slice(&self.piece()[..chunk.len()]);
        }
    }
}

/// The numbers first, first + 1, ..., first + 7.
#[inline(always)]
pub fn eight_from(first: usize) -> u64x8 {
    u64x8::splat(first as u64) + u64x8::from_array([0, 1, 2, 3, 4, 5, 6, 7])
}

/// The word that begins at the given byte.
#[inline(always)]
pub fn word_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap())
}

/// The first N words of a byte string.
pub fn to_words<const N: usize>(bytes: &[u8]) -> [u64; N] {
    from_fn(|i| word_at(bytes, 8 * i))
}

/// Writes words at the beginning of a byte string.
pub fn write_bytes(words: &[u64], bytes: &mut [u8]) {
    for (word, chunk) in words.iter().zip(bytes[..8 * words.len()].chunks_exact_mut(8)) {
        chunk.copy_from_slice(&word.to_le_bytes());
    }
}

/// Concatenates strings of N words in all, without using the heap.
pub fn concat<const N: usize>(parts: &[&[u64]]) -> [u64; N] {
    assert_eq!(parts.iter().map(|part| part.len()).sum::<usize>(), N);
    let mut words = parts.iter().copied().flatten();
    from_fn(|_| *words.next().unwrap())
}
