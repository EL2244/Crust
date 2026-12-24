//! The parameters of the scheme, and a toy set for tests.

use crate::code::Code;
use crate::compress::Tree;

/// A row of A has k = 4032 bits, which are 63 words.
pub const ROW_WORDS: usize = 63;

pub struct Params {
    /// Any change to the compression needs a new label: two noisy copies of a matrix reveal S.
    pub label: u64,
    /// n, the number of rows of A.
    pub rows: usize,
    /// w, the number of rows in a secret set.
    pub weight: usize,
    /// P, the number of secret sets for each of the six blocks.
    pub sets_per_block: usize,
    /// The number of steps in the chain of Tag.
    pub tag_steps: usize,
    /// The number of steps in each of the eight chains of Slow.
    pub slow_steps: usize,
    pub code: Code,
    pub tree: Tree,
}

impl Params {
    pub fn full() -> Self {
        Self {
            label: u64::from_le_bytes(*b"constLPN"),
            rows: 1_371_904,
            weight: 27,
            sets_per_block: 3456,
            tag_steps: 128,
            slow_steps: 1 << 21,
            code: Code {
                high_bits: 10,
                low_bits: 20,
                modulus: 0x409,
                scale: 3,
                global_classes: 24,
                coset_classes: 20,
                deep_classes: 32,
                budgets: [253, 263, 258, 253],
            },
            tree: Tree::new(85 << 20, include_bytes!("compress/compress.tree")),
        }
    }

    /// Small enough for quick tests, and not secure.
    #[cfg(any(test, trace))]
    pub fn toy() -> Self {
        Self {
            label: u64::from_le_bytes(*b"constTOY"),
            rows: 8000,
            weight: 14,
            sets_per_block: 32,
            tag_steps: 2,
            slow_steps: 4,
            code: Code {
                high_bits: 5,
                low_bits: 14,
                modulus: 0x25,
                scale: 32,
                global_classes: 16,
                coset_classes: 16,
                deep_classes: 22,
                budgets: [200, 210, 205, 200],
            },
            tree: Tree::new(1 << 19, include_bytes!("compress/toy.tree")),
        }
    }

    /// L, the number of secret sets.
    pub fn sets(&self) -> usize {
        6 * self.sets_per_block
    }
}
