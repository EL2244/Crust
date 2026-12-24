/// A vector of 512 bits.
#[derive(Clone, Copy, Default)]
#[repr(align(64))]
pub struct Block([u64; 8]);

impl Block {
    #[inline]
    pub fn new(words: [u64; 8]) -> Self {
        Self(words)
    }

    #[inline]
    pub fn words(self) -> [u64; 8] {
        self.0
    }

    #[inline]
    pub fn splat(word: u64) -> Self {
        Self([word; 8])
    }

    #[inline]
    pub fn xor(mut self, other: Self) -> Self {
        for i in 0..8 {
            self.0[i] ^= other.0[i];
        }
        self
    }

    #[inline]
    pub fn and(mut self, other: Self) -> Self {
        for i in 0..8 {
            self.0[i] &= other.0[i];
        }
        self
    }

    /// Shifts each word towards its high end, by fewer than 64 places.
    #[inline]
    pub fn shift_up(mut self, places: u32) -> Self {
        for i in 0..8 {
            self.0[i] <<= places;
        }
        self
    }

    /// Shifts each word towards its low end, by fewer than 64 places.
    #[inline]
    pub fn shift_down(mut self, places: u32) -> Self {
        for i in 0..8 {
            self.0[i] >>= places;
        }
        self
    }
}
