//! Bit vectors held in a `u128`, least significant bit first.

use std::hint::black_box;

#[inline]
pub fn bit(word: u128, index: usize) -> bool {
    (word >> index) & 1 == 1
}

/// The first `count` bits of `word`, where `count < 128`.
#[inline]
pub fn truncate(word: u128, count: usize) -> u128 {
    word & ((1 << count) - 1)
}

/// The inner product over F_2.
#[inline]
pub fn inner_product(a: u128, b: u128) -> bool {
    (a & b).count_ones() % 2 == 1
}

/// All ones if the secret `bit` is set, and otherwise zero.
///
/// `black_box` discourages the compiler from turning a use of the mask into a branch.
#[inline]
pub fn mask(bit: bool) -> u128 {
    let half = black_box((bit as u64).wrapping_neg()) as u128;
    (half << 64) | half
}

/// Sums the words of `basis` that the secret `bits` select. There are at most 128 words.
pub fn combine(basis: &[u128], bits: u128) -> u128 {
    let mut sum = 0;
    for i in 0..basis.len() {
        sum ^= basis[i] & mask(bit(bits, i));
    }
    sum
}

/// The same for public `bits`, none of them beyond the end of `basis`. This takes variable time.
#[inline]
pub fn combine_vartime(basis: &[u128], mut bits: u128) -> u128 {
    let mut sum = 0;
    while bits != 0 {
        sum ^= basis[bits.trailing_zeros() as usize];
        bits &= bits - 1;
    }
    sum
}

/// The number whose little-endian encoding is the `len` bytes from `at`, where `len ≤ 16`.
#[inline]
pub fn load(bytes: &[u8], at: usize, len: usize) -> u128 {
    let mut word = 0;
    for i in 0..len {
        word |= (bytes[at + i] as u128) << (8 * i);
    }
    word
}

/// Appends the first `len` bytes of the little-endian encoding of `word`, where `len ≤ 16`.
#[inline]
pub fn store(bytes: &mut Vec<u8>, word: u128, len: usize) {
    bytes.extend_from_slice(&word.to_le_bytes()[..len]);
}

/// The 128 bits from place `start` of a string of words, which has a word beyond that place.
#[inline]
pub fn window(words: &[u128], start: usize) -> u128 {
    let (word, shift) = (start / 128, start % 128);
    (words[word] >> shift) | (words[word + 1] << 1 << (127 - shift))
}

/// Transposes a 128 × 128 bit matrix, by swapping ever smaller off-diagonal blocks.
pub fn transpose(rows: &mut [u128; 128]) {
    let mut left_columns = u128::MAX;
    for step in 0..7 {
        let width = 64 >> step;
        left_columns ^= left_columns << width;
        for pair in 0..64 {
            let upper = 2 * pair - pair % width;
            let swap = ((rows[upper] >> width) ^ rows[upper + width]) & left_columns;
            rows[upper] ^= swap << width;
            rows[upper + width] ^= swap;
        }
    }
}
