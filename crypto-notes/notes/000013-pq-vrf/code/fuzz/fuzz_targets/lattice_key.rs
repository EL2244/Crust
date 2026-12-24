//! The lattice VRF's parser of keys, and its verifier under changed keys.
#![no_main]

use lattice_vrf::{Proof, PublicKey, SecretKey};
use std::sync::LazyLock;
use vrf_fuzz::edited;

static KEY: LazyLock<SecretKey> = LazyLock::new(|| SecretKey::from_seed(&[1; 32]));
static PROOF: LazyLock<Proof> = LazyLock::new(|| KEY.prove(b"input", &[2; 32]).unwrap());

libfuzzer_sys::fuzz_target!(|edits: &[u8]| {
    let honest = KEY.public_key().as_bytes();
    let bytes = edited(honest, edits);
    let Ok(key) = PublicKey::from_bytes(&bytes) else { return };
    assert_eq!(key.as_bytes(), bytes);
    assert_eq!(key.verify(b"input", &PROOF).is_ok(), bytes == honest);
});
