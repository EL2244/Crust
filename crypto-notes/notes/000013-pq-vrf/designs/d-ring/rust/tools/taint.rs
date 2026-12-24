//! The adapter of code/taint/run.py.

use crate::backend::Keccak;
use crate::mark::*;
use crate::{PublicKey, RING_SIZE, Ring, SecretKey, Statement, Suite, operations, plant};
use vrf_primitives::keccak8::{Permute, States};

/// The byte of a proof at which the hidden leaves' commitments begin. They come out of the seed tree.
const COMMITMENTS: usize = 4056;

fn prove(inputs: &[u8], suite: Suite) -> Vec<u8> {
    let key = SecretKey::from_bytes(&take(inputs, 0));
    let mut keys = [PublicKey::from_bytes(&[0; PublicKey::BYTES]); RING_SIZE];
    keys[777] = release(key.public_key());
    let ring = &Ring::new(&keys).unwrap();
    let statement = Statement { suite, ring, input: b"scope", message: b"message" };
    key.prove(&statement, &take(inputs, SecretKey::BYTES)).unwrap().to_bytes()[COMMITMENTS..].to_vec()
}

fn evaluate(inputs: &[u8]) -> Vec<u8> {
    let key = SecretKey::from_bytes(&take(inputs, 0));
    [&key.evaluate(b"scope").as_bytes()[..], &key.to_bytes()].concat()
}
fn prove_aes(inputs: &[u8]) -> Vec<u8> {
    prove(inputs, Suite::Aes)
}
fn prove_shake(inputs: &[u8]) -> Vec<u8> {
    prove(inputs, Suite::Shake)
}
fn keccak(inputs: &[u8]) -> Vec<u8> {
    let mut states = States(std::array::from_fn(|i| std::array::from_fn(|j| u64::from_le_bytes(take(inputs, 64 * i + 8 * j)))));
    Keccak::permute(&mut states);
    states.0[0].map(u64::to_le_bytes).concat()
}
fn leak_values(inputs: &[u8]) -> Vec<u8> {
    plant!(index, after_ascon, evaluate(inputs)[0]);
    plant!(index, after_aes, prove_aes(inputs)[0]);
    plant!(index, after_shake, prove_shake(inputs)[0]);
    evaluate(inputs)
}
fn leak_challenge(inputs: &[u8]) -> Vec<u8> {
    withhold("challenge.rs");
    prove_aes(inputs)
}
fn leak_keccak(inputs: &[u8]) -> Vec<u8> {
    plant!(index, after_keccak, keccak(inputs)[0]);
    keccak(inputs)
}
fn leak_flags(inputs: &[u8]) -> Vec<u8> {
    [prove_aes(inputs), prove_shake(inputs)].concat()
}

operations! {
    evaluate "Key:20",
    prove_aes "Key:20,Coins:60",
    prove_shake "Key:20,Coins:60",
    keccak "States:1600",
    leak_values "Key:20,Coins:60",
    leak_challenge "Key:20,Coins:60",
    leak_keccak "States:1600",
    leak_flags "Key:20,Coins:60",
}
