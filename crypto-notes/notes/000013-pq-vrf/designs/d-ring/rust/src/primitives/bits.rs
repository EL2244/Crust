//! Bit strings. Everything is little-endian, both in bits and in bytes.
//!
//! A single bit is a `u64` that is 0 or 1, since a `bool` would invite branches.

/// A string of `64 * WORDS` bits. Positions are public, but contents may be secret.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bits<const WORDS: usize>(pub [u64; WORDS]);

impl<const WORDS: usize> Bits<WORDS> {
    pub fn zero() -> Self {
        Self([0; WORDS])
    }

    #[inline]
    pub fn get(&self, position: usize) -> u64 {
        (self.0[position / 64] >> (position % 64)) & 1
    }

    /// The word whose low bits are the `len` bits that begin at `start`.
    pub fn range(&self, start: usize, len: usize) -> u64 {
        let mut word = 0;
        for i in 0..len {
            word |= self.get(start + i) << i;
        }
        word
    }

    /// Puts the low `len` bits of a word at `start`, where there must be zeros.
    pub fn put(&mut self, start: usize, len: usize, word: u64) {
        for i in 0..len {
            self.0[(start + i) / 64] |= ((word >> i) & 1) << ((start + i) % 64);
        }
    }

    #[inline]
    pub fn xor_assign(&mut self, other: &Self) {
        for i in 0..WORDS {
            self.0[i] ^= other.0[i];
        }
    }
}

impl<const WORDS: usize> Default for Bits<WORDS> {
    fn default() -> Self {
        Self::zero()
    }
}

/// The value at `x` of the linear form over F_2 whose coefficients are `form`.
pub fn apply_form(form: u128, x: u128) -> u64 {
    ((form & x).count_ones() & 1) as u64
}

/// The word whose low bits are the `len` bits of `bytes` that begin at bit `start`.
pub fn read(bytes: &[u8], start: usize, len: usize) -> u64 {
    let mut word = 0;
    for i in 0..len {
        word |= (((bytes[(start + i) / 8] >> ((start + i) % 8)) & 1) as u64) << i;
    }
    word
}

/// Puts the low `len` bits of a word at bit `start`, where there must be zeros.
pub fn write(bytes: &mut [u8], start: usize, len: usize, word: u64) {
    for i in 0..len {
        bytes[(start + i) / 8] |= (((word >> i) & 1) as u8) << ((start + i) % 8);
    }
}

/// The `N` words that begin at bit `start`.
pub fn read_words<const N: usize>(bytes: &[u8], start: usize) -> [u64; N] {
    let mut words = [0; N];
    for i in 0..N {
        words[i] = read(bytes, start + 64 * i, 64);
    }
    words
}

/// Puts words at bit `start`, where there must be zeros.
pub fn write_words(bytes: &mut [u8], start: usize, words: &[u64]) {
    for i in 0..words.len() {
        write(bytes, start + 64 * i, 64, words[i]);
    }
}

/// The 128 bits that begin at bit `start`.
pub fn read_block(bytes: &[u8], start: usize) -> u128 {
    read(bytes, start, 64) as u128 | (read(bytes, start + 64, 64) as u128) << 64
}

/// Puts 128 bits at bit `start`, where there must be zeros.
pub fn write_block(bytes: &mut [u8], start: usize, block: u128) {
    write(bytes, start, 64, block as u64);
    write(bytes, start + 64, 64, (block >> 64) as u64);
}
