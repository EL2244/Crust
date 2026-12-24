//! The machine types under the proofs: elements of F_2^128, and vectors of 512 bits.
//!
//! Each has a portable version and one on x86-64 intrinsics, which holds the crate's only `unsafe`
//! code. The choice is made at compile time, from the target's features. The feature
//! `portable` picks the portable versions on every target.

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    not(feature = "portable")
))]
mod avx512;
#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    not(feature = "portable")
)))]
mod block;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "pclmulqdq",
    not(feature = "portable")
))]
mod pclmul;
#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "pclmulqdq",
    not(feature = "portable")
)))]
mod poly;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    not(feature = "portable")
))]
pub use avx512::Block;
#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx512f",
    not(feature = "portable")
)))]
pub use block::Block;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "pclmulqdq",
    not(feature = "portable")
))]
pub use pclmul::{Gf128, Unreduced, clmul};
#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "pclmulqdq",
    not(feature = "portable")
)))]
pub use poly::{Gf128, Unreduced, clmul};

#[cfg(test)]
mod tests {
    use vrf_primitives::field;

    use super::*;

    fn samples() -> Vec<u128> {
        let random = (0..20).map(|i| crate::hash::tree(0, i, 0)[0]);
        random.chain([0, 1, 1 << 127, u128::MAX]).collect()
    }

    /// Whichever version was compiled agrees with the portable arithmetic.
    #[test]
    fn products_are_the_portable_ones() {
        let (mut sum, mut expected) = (Unreduced::zero(), 0);
        for a in samples() {
            for b in samples() {
                let (x, y) = (Gf128::new(a), Gf128::new(b));
                assert_eq!(x.mul(y).bits(), field::mul(a, b));
                assert_eq!(x.add(y).bits(), a ^ b);
                assert_eq!(clmul(a as u64, b as u64), field::clmul(a as u64, b as u64));
                sum.add_product(x, y);
                expected ^= field::mul(a, b);
                assert_eq!(sum.reduce().bits(), expected);
            }
        }
    }

    #[test]
    fn blocks_act_word_by_word() {
        let words: Vec<u64> = samples().iter().map(|&x| x as u64).collect();
        let a: [u64; 8] = words[..8].try_into().unwrap();
        let b: [u64; 8] = words[16..].try_into().unwrap();
        let each = |f: fn(u64, u64) -> u64| std::array::from_fn(|i| f(a[i], b[i]));
        let (x, y) = (Block::new(a), Block::new(b));
        assert_eq!(x.xor(y).words(), each(|a, b| a ^ b));
        assert_eq!(x.and(y).words(), each(|a, b| a & b));
        assert_eq!(x.shift_up(13).words(), each(|a, _| a << 13));
        assert_eq!(x.shift_down(13).words(), each(|a, _| a >> 13));
        assert_eq!(Block::splat(a[0]).words(), [a[0]; 8]);
    }
}
