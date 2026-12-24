//! The six kernels that benefit from special instructions.
//!
//! Each runs on AES-NI, PCLMULQDQ, AVX2 or AVX-512 if the processor has what it
//! needs, and in [`portable`] otherwise.

mod portable;
#[cfg(all(target_arch = "x86_64", not(feature = "portable")))]
#[allow(unsafe_code)]
mod x86;

use vrf_primitives::keccak8::{Permute, States};

use crate::primitives::field::Gf128;

/// Sixteen bytes, as a little-endian number.
pub type Block = u128;

/// The number of AES keys or Keccak states that are processed together.
pub const BATCH: usize = 8;

macro_rules! dispatch {
    ($features:ident, $kernel:ident($($argument:expr),*)) => {{
        #[cfg(all(target_arch = "x86_64", not(feature = "portable")))]
        if let Some(cpu) = x86::$features::detect() {
            return cpu.$kernel($($argument),*);
        }
        portable::$kernel($($argument),*)
    }};
}

/// The product of two elements.
#[inline]
pub fn mul(a: Gf128, b: Gf128) -> Gf128 {
    dispatch!(Clmul, mul(a, b))
}

/// The inner product of two vectors of equal length.
pub fn dot(a: &[Gf128], b: &[Gf128]) -> Gf128 {
    assert!(a.len() == b.len());
    dispatch!(Clmul, dot(a, b))
}

/// Multiplies each element of `a` by the same element of `b`.
pub fn mul_each<const N: usize>(a: &mut [Gf128; N], b: &[Gf128; N]) {
    dispatch!(Clmul, mul_each(a, b))
}

/// For each AES-128 key and its nonce, encrypts `nonce ^ i` for `i` in `0..N`.
pub fn aes128_ctr<const N: usize>(
    keys: &[Block; BATCH],
    nonces: &[Block; BATCH],
) -> [[Block; N]; BATCH] {
    dispatch!(AesNi, aes128_ctr(keys, nonces))
}

/// Sets `out[i]` to the AES-256 encryption of `nonce ^ i`.
pub fn aes256_ctr(key: &[Block; 2], nonce: Block, out: &mut [Block]) {
    dispatch!(AesNi, aes256_ctr(key, nonce, out))
}

/// The Keccak permutation on a batch of states.
pub struct Keccak;

impl Permute for Keccak {
    fn permute(states: &mut States) {
        dispatch!(Avx, keccak_batch(states))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::array::from_fn;

    /// Reads a block that is written in the byte order of FIPS 197.
    fn block(bytes: u128) -> Block {
        bytes.swap_bytes()
    }

    #[test]
    fn aes_matches_fips_197_appendix_c() {
        let key = [
            0x000102030405060708090a0b0c0d0e0f,
            0x101112131415161718191a1b1c1d1e1f,
        ]
        .map(block);
        let plaintext = block(0x00112233445566778899aabbccddeeff);

        for encrypt in [aes128_ctr::<1>, portable::aes128_ctr] {
            let expected = [[block(0x69c4e0d86a7b0430d8cdb78070b4c55a)]; BATCH];
            assert_eq!(encrypt(&[key[0]; BATCH], &[plaintext; BATCH]), expected);
        }
        for encrypt in [aes256_ctr, portable::aes256_ctr] {
            let mut out = [Block::default()];
            encrypt(&key, plaintext, &mut out);
            assert_eq!(out, [block(0x8ea2b7ca516745bfeafc49904b496089)]);
        }
    }

    #[test]
    fn the_selected_backend_agrees_with_the_portable_one() {
        for trial in 0..if cfg!(miri) { 2 } else { 100 } {
            let key = [trial | 1 << 64, 2 | 3 << 64];
            let (mut random, mut expected) = ([Block::default(); 101], [Block::default(); 101]);
            aes256_ctr(&key, trial | 4 << 64, &mut random);
            portable::aes256_ctr(&key, trial | 4 << 64, &mut expected);
            assert_eq!(random, expected);

            let (a, b) = (from_fn(|i| random[i]), from_fn(|i| random[BATCH + i]));
            assert_eq!(aes128_ctr::<13>(&a, &b), portable::aes128_ctr(&a, &b));

            let (a, b) = (a.map(Gf128), b.map(Gf128));
            assert_eq!(mul(a[0], b[0]), portable::mul(a[0], b[0]));
            assert_eq!(dot(&a, &b), portable::dot(&a, &b));
            let (mut products, mut expected) = (a, a);
            mul_each(&mut products, &b);
            portable::mul_each(&mut expected, &b);
            assert_eq!(products, expected);

            let word = |k: usize| (random[k / 2] >> (64 * (k % 2))) as u64;
            let mut states = States(from_fn(|i| from_fn(|j| word(BATCH * i + j))));
            let mut expected = states;
            Keccak::permute(&mut states);
            portable::keccak_batch(&mut expected);
            assert_eq!(states.0, expected.0);
        }
    }

    #[test]
    #[should_panic]
    fn a_longer_first_vector_is_refused() {
        dot(&[Gf128(1); 2], &[Gf128(1); 1]);
    }
}
