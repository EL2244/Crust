//! Strings of 128 bits: seeds, labels and cipher blocks. Their encoding is little-endian.

use std::ops::BitXorAssign;

pub use super::backend::Block;
use super::bits::load;

impl Block {
    pub const BYTES: usize = 16;
    pub const ZERO: Self = Self::new(0);

    /// The `len ≤ 16` bytes from `at`, padded with zeros.
    #[inline]
    pub fn load(bytes: &[u8], at: usize, len: usize) -> Self {
        Self::new(load(bytes, at, len))
    }

    #[inline]
    pub fn to_bytes(self) -> [u8; Self::BYTES] {
        self.bits().to_le_bytes()
    }
}

impl BitXorAssign for Block {
    #[inline]
    fn bitxor_assign(&mut self, other: Self) {
        *self = *self ^ other;
    }
}
