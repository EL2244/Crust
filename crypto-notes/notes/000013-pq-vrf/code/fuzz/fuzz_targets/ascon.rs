//! The Ascon VRF's parsers and verifier, at the three sets.
#![no_main]

use ascon_vrf::{Params, Proof, PublicKey, SecretKey};
use std::sync::LazyLock;
use vrf_fuzz::{chosen, edited};

/// The key and the proof.
static HONEST: LazyLock<[(Params, Vec<u8>); 3]> = LazyLock::new(|| {
    let key = SecretKey::from_bytes(&[1; SecretKey::BYTES]);
    Params::ALL.map(|set| (set, [&key.public_key().to_bytes()[..], &key.prove(set, b"input").1.to_bytes()].concat()))
});

libfuzzer_sys::fuzz_target!(|input: &[u8]| {
    let ((set, honest), edits) = chosen(&*HONEST, input);
    let bytes = edited(honest, edits);
    let Some((key, proof)) = bytes.split_at_checked(PublicKey::BYTES) else { return };
    let Ok(parsed) = Proof::from_bytes(*set, proof) else { return };
    assert_eq!(parsed.to_bytes(), proof);
    assert_eq!(PublicKey::try_from(key).unwrap().verify(b"input", &parsed).is_ok(), bytes == *honest);
});
