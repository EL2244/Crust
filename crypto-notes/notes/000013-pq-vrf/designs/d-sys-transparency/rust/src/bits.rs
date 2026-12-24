//! Bits and bit strings that may be secret.
//!
//! A string is a list of 64-bit words, lowest first, and its user knows its length.

use std::hint::black_box;

/// One bit. It is not a `bool`, so that every branch on one is marked by [`Bit::is_set`].
#[derive(Clone, Copy)]
pub struct Bit(u64);

impl Bit {
    /// Reads one bit of a string.
    #[inline]
    pub fn of(words: &[u64], index: usize) -> Self {
        Self((words[index / 64] >> (index % 64)) & 1)
    }

    /// Reads one bit of a number.
    #[inline]
    pub fn of_number(number: u128, index: usize) -> Self {
        Self((number >> index) as u64 & 1)
    }

    /// The inner product of two vectors over F_2.
    pub fn dot(a: u128, b: u128) -> Self {
        let mut x = a & b;
        for i in 0..7_usize {
            x ^= x >> (1_usize << i);
        }
        Self(x as u64 & 1)
    }

    /// All zeros or all ones. The barrier discourages the optimiser from making it a branch.
    #[inline]
    pub fn mask(self) -> u64 {
        black_box(self.0.wrapping_neg())
    }

    /// Gives the value of a bit that is public.
    #[inline]
    pub fn is_set(self) -> bool {
        self.0 == 1
    }
}

/// The number of words in a string of `len` bits.
pub fn words(len: usize) -> usize {
    len.div_ceil(64)
}

pub fn zeros(len: usize) -> Vec<u64> {
    vec![0; words(len)]
}

/// Adds a bit at one place.
#[inline]
pub fn put(string: &mut [u64], index: usize, bit: Bit) {
    string[index / 64] ^= bit.0 << (index % 64);
}

/// Adds `count` bits of another string, from its start, at the places from `start` on.
pub fn put_all(string: &mut [u64], start: usize, other: &[u64], count: usize) {
    for i in 0..count {
        put(string, start + i, Bit::of(other, i));
    }
}

/// Adds a string that is no longer.
#[inline]
pub fn add(string: &mut [u64], other: &[u64]) {
    let string = &mut string[..other.len()];
    for i in 0..other.len() {
        string[i] ^= other[i];
    }
}

/// The first `len` bits of a string.
pub fn cut(string: &[u64], len: usize) -> Vec<u64> {
    let mut out = string[..words(len)].to_vec();
    if len % 64 != 0 {
        out[len / 64] &= (1 << (len % 64)) - 1;
    }
    out
}

/// The `len` bits of some bytes from bit `start` on.
pub fn read(bytes: &[u8], start: usize, len: usize) -> Vec<u64> {
    let mut out = zeros(len);
    for i in 0..len {
        let byte = bytes[(start + i) / 8] >> ((start + i) % 8);
        put(&mut out, i, Bit(byte as u64 & 1));
    }
    out
}

/// Appends the first `count` bytes of a string.
pub fn write(out: &mut Vec<u8>, string: &[u64], count: usize) {
    for i in 0..count {
        out.push((string[i / 8] >> (8 * (i % 8))) as u8);
    }
}

/// The `N` bytes from place `at` on.
#[inline]
pub fn take<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&bytes[at..at + N]);
    out
}

/// The little-endian word at place `at`.
#[inline]
pub fn load(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(take::<8>(bytes, at))
}

/// The little-endian 128-bit number at place `at`.
#[inline]
pub fn load_number(bytes: &[u8], at: usize) -> u128 {
    u128::from_le_bytes(take::<16>(bytes, at))
}
