//! The parameters of the design's "Ascon" row at 2^10, from `calc.py`'s "small"
//! preset. The letters are those of the protocol.

/// The number of keys in a ring.
pub const RING_SIZE: usize = 1024;

/// d, the degree of the constraints.
pub const DEGREE: usize = 9;

/// The lengths of the selector's one-hot vectors. Their product is 1,152.
pub const SELECTOR_LENGTHS: [usize; DEGREE] = [3, 3, 2, 2, 2, 2, 2, 2, 2];

/// The selector commits to all but the last entry of each vector.
pub const SELECTOR_BITS: usize = 11;

/// ℓ, which counts the key, k1 AND k2, three Ascon states and the selector.
pub const WITNESS_BITS: usize = 160 + 64 + 3 * 320 + SELECTOR_BITS;

/// The number of words that hold ℓ bits.
pub const WITNESS_WORDS: usize = 19;

/// τ, the number of groups of leaves.
pub const GROUPS: usize = 11;

/// The length of a leaf's index within its group.
pub const INDEX_BITS: usize = 11;

/// b, the length of the last challenge Δ.
pub const CHALLENGE_BITS: usize = GROUPS * INDEX_BITS;

/// g, the number of further hash bits that must be zero for Δ to count.
pub const GRINDING_BITS: u32 = 9;

/// T, the most seeds that an opening may have.
pub const MAX_OPENED_SEEDS: usize = 106;

/// The number of rows in the matrix R, each of which has its own mask.
pub const LINE_CHECKS: usize = 4;

/// The number of masks that hide the polynomial A.
pub const POLYNOMIAL_MASKS: usize = DEGREE - 1;

/// The number of masks in all.
pub const MASKS: usize = POLYNOMIAL_MASKS + LINE_CHECKS;

/// The number of products of bits in the residue masks' bilinear algorithm.
pub const PRODUCTS: usize = 312;

/// The randomness in a proof: a salt, two seeds and one byte for each mask.
pub const COIN_BYTES: usize = 3 * 16 + MASKS;

/// The generator that expands the seed tree and the challenge vectors.
///
/// Keys, outputs and the size of a proof are the same in both suites, but a
/// proof verifies only in the suite for which it was made. The proved bounds
/// hold for keys that are used in one suite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Suite {
    /// AES, treated as an ideal cipher. The design's table quotes this suite's times.
    Aes = 0,
    /// SHAKE128, treated as a random oracle.
    Shake = 1,
}

/// A 256-bit hash.
pub type Digest = [u64; 4];

/// An Ascon state, as its five lanes.
pub type Lanes = [u64; 5];
