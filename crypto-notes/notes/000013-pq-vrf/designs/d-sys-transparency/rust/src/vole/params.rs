//! The sizes of the proof system.

/// The greatest degree of a constraint.
pub const DEGREE: usize = 9;
/// The number τ of groups of leaves.
pub const GROUPS: usize = 11;
pub const GROUP_BITS: usize = 11;
/// The 2^11 leaves of a group.
pub const GROUP_SIZE: usize = 2048;
/// The number b = 11·11 of bits in Δ.
pub const DELTA_BITS: usize = 121;
/// The proof of work g. A false proof passes the last challenge with probability 9/2^(b+g).
pub const GRINDING_BITS: u32 = 9;
/// The number T of seeds that a proof has room for.
pub const MAX_OPENED_SEEDS: usize = 106;
/// The number of masks that blind the final polynomial, one less than the degree.
pub const BLINDERS: usize = 8;
/// The number of random combinations in the line check.
pub const CHECKS: usize = 4;
