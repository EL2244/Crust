//! The Ascon ring VRF's parser and verifier, in both suites.
#![no_main]

use ascon_ring_vrf::{COIN_BYTES, Proof, PublicKey, RING_SIZE, Ring, SecretKey, Statement, Suite};
use std::sync::LazyLock;
use vrf_fuzz::{chosen, edited};

static KEY: LazyLock<SecretKey> = LazyLock::new(|| SecretKey::from_bytes(&[1; SecretKey::BYTES]));
static RING: LazyLock<Ring> = LazyLock::new(|| {
    let mut keys = [PublicKey::from_bytes(&[0; PublicKey::BYTES]); RING_SIZE];
    keys[777] = KEY.public_key();
    Ring::new(&keys).unwrap()
});
static HONEST: LazyLock<[(Suite, [u8; Proof::BYTES]); 2]> = LazyLock::new(|| {
    [Suite::Aes, Suite::Shake].map(|suite| (suite, KEY.prove(&statement(suite), &[2; COIN_BYTES]).unwrap().to_bytes()))
});

fn statement(suite: Suite) -> Statement<'static> {
    Statement { suite, ring: &RING, input: b"input", message: b"message" }
}

libfuzzer_sys::fuzz_target!(|input: &[u8]| {
    let ((suite, honest), edits) = chosen(&*HONEST, input);
    let bytes = edited(honest, edits);
    let Ok(proof) = Proof::from_bytes(&bytes) else { return };
    assert_eq!(proof.to_bytes(), *bytes);
    assert_eq!(proof.verify(&statement(*suite)).is_ok(), bytes == honest);
});
