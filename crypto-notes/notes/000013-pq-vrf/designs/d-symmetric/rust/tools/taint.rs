//! The adapter of code/taint/run.py.

use crate::mark::*;
use crate::primitives::bits::{bit, mask};
use crate::{Params, SecretKey, operations, plant};

fn key(inputs: &[u8]) -> SecretKey {
    SecretKey::from_bytes(&take(&[&inputs[17..], &inputs[..17]].concat(), 0))
}
fn prove(inputs: &[u8], params: Params) -> Vec<u8> {
    key(inputs).prove(params, b"input").1.to_bytes()
}

fn evaluate(inputs: &[u8]) -> Vec<u8> {
    key(inputs).evaluate(b"input").to_bytes().to_vec()
}
fn prove_recommended(inputs: &[u8]) -> Vec<u8> {
    prove(inputs, Params::Recommended)
}
fn prove_fast(inputs: &[u8]) -> Vec<u8> {
    prove(inputs, Params::Fast)
}
fn prove_slow(inputs: &[u8]) -> Vec<u8> {
    prove(inputs, Params::Slow)
}
fn leak_values(inputs: &[u8]) -> Vec<u8> {
    let proof = prove_fast(inputs);
    plant!(branch, output_byte, evaluate(inputs)[0]);
    plant!(index, commitment_byte, proof[proof.len() - 20]);
    plant!(index, top_of_mask, mask(bit(inputs[0] as u128, 0)) >> 120);
    proof
}
fn leak_challenge(inputs: &[u8]) -> Vec<u8> {
    withhold(".rs");
    prove_fast(inputs)
}
use prove_fast as leak_flags;

operations! {
    evaluate "Key:17,seed:16",
    prove_recommended "Key:17,seed:16",
    prove_fast "Key:17,seed:16",
    prove_slow "Key:17,seed:16",
    leak_values "Key:17,seed:16",
    leak_challenge "Key:17,seed:16",
    leak_flags "Key:17,seed:16",
}
