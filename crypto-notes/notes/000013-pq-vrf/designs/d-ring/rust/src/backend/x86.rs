//! The kernels for x86-64, and the crate's only unsafe code.
//!
//! A value of [`Clmul`], [`AesNi`] or [`Avx`] can be obtained only by detecting
//! the features that it names. Each unsafe block calls a safe function that was
//! compiled for those features. No raw pointers are used.

use std::arch::x86_64::*;

use vrf_primitives::keccak8::{self, States};

use super::{BATCH, Block};
use crate::primitives::field::Gf128;

/// X^128, reduced.
const X128: Block = 0x87;

pub struct Clmul(());

impl Clmul {
    pub fn detect() -> Option<Self> {
        (is_x86_feature_detected!("pclmulqdq") && is_x86_feature_detected!("avx"))
            .then_some(Self(()))
    }

    pub fn mul(self, a: Gf128, b: Gf128) -> Gf128 {
        // SAFETY: `detect` found PCLMULQDQ and AVX.
        unsafe { mul(a, b) }
    }

    pub fn dot(self, a: &[Gf128], b: &[Gf128]) -> Gf128 {
        // SAFETY: `detect` found PCLMULQDQ and AVX.
        unsafe { dot(a, b) }
    }

    pub fn mul_each(self, a: &mut [Gf128], b: &[Gf128]) {
        // SAFETY: `detect` found PCLMULQDQ and AVX.
        unsafe { mul_each(a, b) }
    }
}

pub struct AesNi(());

impl AesNi {
    pub fn detect() -> Option<Self> {
        (is_x86_feature_detected!("aes") && is_x86_feature_detected!("avx")).then_some(Self(()))
    }

    pub fn aes128_ctr<const N: usize>(
        self,
        keys: &[Block; BATCH],
        nonces: &[Block; BATCH],
    ) -> [[Block; N]; BATCH] {
        // SAFETY: `detect` found AES-NI and AVX.
        unsafe { aes128_ctr(keys, nonces) }
    }

    pub fn aes256_ctr(self, key: &[Block; 2], nonce: Block, out: &mut [Block]) {
        // SAFETY: `detect` found AES-NI and AVX.
        unsafe { aes256_ctr(key, nonce, out) }
    }
}

pub struct Avx {
    has_avx512: bool,
}

impl Avx {
    pub fn detect() -> Option<Self> {
        let has_avx512 = is_x86_feature_detected!("avx512f");
        is_x86_feature_detected!("avx2").then_some(Self { has_avx512 })
    }

    pub fn keccak_batch(self, states: &mut States) {
        if self.has_avx512 {
            // SAFETY: `detect` found AVX-512F.
            unsafe { keccak_avx512(states) }
        } else {
            // SAFETY: `detect` found AVX2.
            unsafe { keccak_avx2(states) }
        }
    }
}

#[target_feature(enable = "avx512f")]
fn keccak_avx512(states: &mut States) {
    keccak8::permute(states);
}

#[target_feature(enable = "avx2")]
fn keccak_avx2(states: &mut States) {
    keccak8::permute(states);
}

#[inline]
#[target_feature(enable = "avx")]
fn load(x: Block) -> __m128i {
    _mm_set_epi64x((x >> 64) as i64, x as i64)
}

#[inline]
#[target_feature(enable = "avx")]
fn store(x: __m128i) -> Block {
    let (low, high) = (_mm_extract_epi64::<0>(x), _mm_extract_epi64::<1>(x));
    Block::from(low as u64) | Block::from(high as u64) << 64
}

#[inline]
#[target_feature(enable = "pclmulqdq,avx")]
fn dot(a: &[Gf128], b: &[Gf128]) -> Gf128 {
    // The unreduced sum is low + middle X^64 + high X^128.
    let [mut low, mut middle, mut high] = [_mm_setzero_si128(); 3];
    for (a, b) in a.iter().zip(b) {
        let (a, b) = (load(a.0), load(b.0));
        low = _mm_xor_si128(low, _mm_clmulepi64_si128::<0x00>(a, b));
        middle = _mm_xor_si128(middle, _mm_clmulepi64_si128::<0x01>(a, b));
        middle = _mm_xor_si128(middle, _mm_clmulepi64_si128::<0x10>(a, b));
        high = _mm_xor_si128(high, _mm_clmulepi64_si128::<0x11>(a, b));
    }
    let times_x64 = |x| {
        let overflow = _mm_clmulepi64_si128::<0x01>(x, load(X128));
        _mm_xor_si128(_mm_slli_si128::<8>(x), overflow)
    };
    middle = _mm_xor_si128(middle, times_x64(high));
    Gf128(store(_mm_xor_si128(low, times_x64(middle))))
}

#[target_feature(enable = "pclmulqdq,avx")]
fn mul(a: Gf128, b: Gf128) -> Gf128 {
    dot(&[a], &[b])
}

#[target_feature(enable = "pclmulqdq,avx")]
fn mul_each(a: &mut [Gf128], b: &[Gf128]) {
    for (a, b) in a.iter_mut().zip(b) {
        *a = dot(&[*a], &[*b]);
    }
}

const AES_ROUND_CONSTANTS: [i32; 10] = [1, 2, 4, 8, 16, 32, 64, 128, 0x1b, 0x36];

/// Adds `word`, given in all four columns, to the running sums of `key`'s columns.
#[inline]
#[target_feature(enable = "avx")]
fn next_round_key(key: __m128i, word: __m128i) -> __m128i {
    let key = _mm_xor_si128(key, _mm_slli_si128::<4>(key));
    let key = _mm_xor_si128(key, _mm_slli_si128::<8>(key));
    _mm_xor_si128(key, word)
}

/// Puts `SubWord(RotWord(last column)) ^ constant` in all four columns.
///
/// ShiftRows does nothing to equal columns, so AESENCLAST can stand in for the
/// much slower AESKEYGENASSIST.
#[inline]
#[target_feature(enable = "aes,avx")]
fn sub_rot_word(key: __m128i, constant: i32) -> __m128i {
    let rotated = _mm_shuffle_epi8(key, _mm_set1_epi32(0x0c0f_0e0d));
    _mm_aesenclast_si128(rotated, _mm_set1_epi32(constant))
}

#[target_feature(enable = "aes,avx")]
fn aes128_ctr<const N: usize>(
    keys: &[Block; BATCH],
    nonces: &[Block; BATCH],
) -> [[Block; N]; BATCH] {
    // The inner loops run across the batch, which keeps the AES unit's pipeline full.
    let mut schedule = [keys.map(|key| load(key)); 11];
    for (round, constant) in AES_ROUND_CONSTANTS.into_iter().enumerate() {
        for (i, key) in schedule[round].into_iter().enumerate() {
            schedule[round + 1][i] = next_round_key(key, sub_rot_word(key, constant));
        }
    }
    let [first, middle @ .., last] = &schedule;

    let mut out = [[Block::default(); N]; BATCH];
    for counter in 0..N {
        let mut states = *first;
        for (state, nonce) in states.iter_mut().zip(nonces) {
            *state = _mm_xor_si128(*state, load(nonce ^ counter as Block));
        }
        for round_keys in middle {
            for (state, key) in states.iter_mut().zip(round_keys) {
                *state = _mm_aesenc_si128(*state, *key);
            }
        }
        for (i, blocks) in out.iter_mut().enumerate() {
            blocks[counter] = store(_mm_aesenclast_si128(states[i], last[i]));
        }
    }
    out
}

#[target_feature(enable = "aes,avx")]
fn aes256_ctr(key: &[Block; 2], nonce: Block, out: &mut [Block]) {
    let mut schedule = [load(key[0]); 15];
    schedule[1] = load(key[1]);
    for round in 2..schedule.len() {
        let previous = schedule[round - 1];
        let word = match round % 2 {
            0 => sub_rot_word(previous, AES_ROUND_CONSTANTS[round / 2 - 1]),
            _ => _mm_aesenclast_si128(_mm_shuffle_epi32::<0xff>(previous), _mm_setzero_si128()),
        };
        schedule[round] = next_round_key(schedule[round - 2], word);
    }
    let [first, middle @ .., last] = schedule;

    for (counter, block) in (0..).zip(out) {
        let mut state = _mm_xor_si128(load(nonce ^ counter), first);
        for key in middle {
            state = _mm_aesenc_si128(state, key);
        }
        *block = store(_mm_aesenclast_si128(state, last));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_keccak_kernels_agree_with_the_portable_one() {
        let Some(detected) = Avx::detect() else {
            return;
        };
        let start = States(std::array::from_fn(|i| [i as u64 + 1; BATCH]));
        let mut expected = start;
        keccak8::permute(&mut expected);
        for has_avx512 in [false, detected.has_avx512] {
            let mut states = start;
            Avx { has_avx512 }.keccak_batch(&mut states);
            assert_eq!(states.0, expected.0);
        }
    }
}
