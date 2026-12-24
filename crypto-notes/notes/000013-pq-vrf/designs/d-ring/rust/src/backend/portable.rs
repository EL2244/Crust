//! The kernels in safe Rust, from the crate `vrf-primitives`.
//!
//! There are no lookup tables. The field arithmetic takes constant time only
//! where integer multiplication does.

use vrf_primitives::keccak8::{self, States};
use vrf_primitives::{aes, field};

use super::{BATCH, Block};
use crate::primitives::field::Gf128;

pub fn keccak_batch(states: &mut States) {
    keccak8::permute(states);
}

pub fn mul(a: Gf128, b: Gf128) -> Gf128 {
    Gf128(field::mul(a.0, b.0))
}

pub fn dot(a: &[Gf128], b: &[Gf128]) -> Gf128 {
    let mut sum = field::Unreduced::zero();
    for i in 0..a.len() {
        sum.add_product(a[i].0, b[i].0);
    }
    Gf128(sum.reduce())
}

pub fn mul_each<const N: usize>(a: &mut [Gf128; N], b: &[Gf128; N]) {
    for i in 0..N {
        a[i] = mul(a[i], b[i]);
    }
}

pub fn aes128_ctr<const N: usize>(
    keys: &[Block; BATCH],
    nonces: &[Block; BATCH],
) -> [[Block; N]; BATCH] {
    let mut out = [[0; N]; BATCH];
    for i in 0..BATCH {
        aes::aes128(keys[i]).fill(nonces[i], &mut out[i]);
    }
    out
}

pub fn aes256_ctr(key: &[Block; 2], nonce: Block, out: &mut [Block]) {
    aes::aes256(key[0], key[1]).fill(nonce, out);
}
