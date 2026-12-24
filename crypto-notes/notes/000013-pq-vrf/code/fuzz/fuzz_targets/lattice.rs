//! The lattice VRF's parser of proofs and its verifier.
#![no_main]

use lattice_vrf::{Proof, SecretKey};
use std::sync::LazyLock;
use vrf_fuzz::edited;

static KEY: LazyLock<SecretKey> = LazyLock::new(|| SecretKey::from_seed(&[1; 32]));
static HONEST: LazyLock<Vec<u8>> = LazyLock::new(|| KEY.prove(b"input", &[2; 32]).unwrap().to_bytes());

libfuzzer_sys::fuzz_target!(|edits: &[u8]| {
    let bytes = edited(&HONEST, edits);
    let Ok(proof) = Proof::from_bytes(&bytes) else { return };
    assert_eq!(proof.to_bytes(), bytes);
    assert_eq!(KEY.public_key().verify(b"input", &proof).is_ok(), bytes == *HONEST);
});
