//! The adapter of code/taint/run.py.

use crate::mark::*;
use crate::{SecretKey, operations};
use vrf_primitives::mxcsr::Flags;

fn assert_in_vectors(bytes: &[u8]) {
    let hex: String = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
    assert!(include_str!("../vectors/more_vectors.json").contains(&format!("\"{hex}\"")));
}

fn prove(inputs: &[u8]) -> Vec<u8> {
    let key = SecretKey::from_seed(&take(inputs, 0));
    let output = key.evaluate(b"input");
    std::hint::black_box(key.prove(b"input", &take(inputs, 32)).unwrap().to_bytes());
    output.as_bytes().to_vec()
}
/// Between them, these two test vectors have attempts dropped at each of steps 3 to 6.
fn prove_vectors(_: &[u8]) -> Vec<u8> {
    let key = SecretKey::from_seed(&secret(std::array::from_fn(|i| i as u8)));
    for byte in [0x10, 0x48] {
        let input = vec![byte; byte as usize];
        assert_in_vectors(release(key.evaluate(&input)).as_bytes());
        assert_in_vectors(&key.prove(&input, &secret([byte; 32])).unwrap().to_bytes());
    }
    Vec::new()
}
/// A test vector whose first attempt passes. The flags of MXCSR are set here for all calls but the one named.
fn single_but(call: usize) -> Vec<u8> {
    let flags = |other| (call != other).then(Flags::set);
    let held = flags(0);
    let key = SecretKey::from_seed(&secret(std::array::from_fn(|i| i as u8)));
    drop(held);
    let held = flags(1);
    let output = key.evaluate(&[7; 7]);
    drop(held);
    if call == 2 {
        std::hint::black_box(key.prove(&[7; 7], &secret([7; 32])).unwrap().to_bytes());
    }
    output.as_bytes().to_vec()
}
fn single(_: &[u8]) -> Vec<u8> {
    let key = SecretKey::from_seed(&secret(std::array::from_fn(|i| i as u8)));
    std::hint::black_box(key.prove(&[7; 7], &secret([7; 32])).unwrap().to_bytes());
    key.evaluate(&[7; 7]).as_bytes().to_vec()
}
fn leak_flags_key(_: &[u8]) -> Vec<u8> {
    single_but(0)
}
fn leak_flags_value(_: &[u8]) -> Vec<u8> {
    single_but(1)
}
fn leak_flags_proof(_: &[u8]) -> Vec<u8> {
    single_but(2)
}
fn leak_key(inputs: &[u8]) -> Vec<u8> {
    withhold("keys.rs");
    SecretKey::from_seed(&take(inputs, 0)).evaluate(b"input").as_bytes().to_vec()
}
fn leak_output(inputs: &[u8]) -> Vec<u8> {
    let output = SecretKey::from_seed(&take(inputs, 0)).evaluate(b"input");
    crate::plant!(branch, output_byte, output.as_bytes()[0]);
    output.as_bytes().to_vec()
}
fn leak_claim(inputs: &[u8]) -> Vec<u8> {
    withhold("claim.rs");
    prove(inputs)
}
fn leak_state(inputs: &[u8]) -> Vec<u8> {
    withhold("prove.rs");
    prove(inputs)
}
use {prove as leak_exit_both, prove as leak_exit_coins, prove as leak_exit_seed};

operations! {
    prove "Seed:32,Coins:32",
    prove_vectors "Zero:1",
    single "Zero:1",
    leak_flags_key "Zero:1",
    leak_flags_value "Zero:1",
    leak_flags_proof "Zero:1",
    leak_key "Seed:32",
    leak_output "Seed:32",
    leak_claim "Seed:32,Coins:32",
    leak_state "Seed:32,Coins:32",
    leak_exit_both "Seed:32,Coins:32",
    leak_exit_seed "Seed:32,coins:32",
    leak_exit_coins "seed:32,Coins:32",
}
