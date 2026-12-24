//! The Merkle table's parsers and verifier.
#![no_main]

use std::sync::LazyLock;
use table_vrf::table::{Proof, PublicKey, SecretKey};
use table_vrf::{Seed, Slot};
use vrf_fuzz::{edited, number};

/// The key, the slot and the proof.
static HONEST: LazyLock<Vec<u8>> = LazyLock::new(|| {
    let key = SecretKey::generate(Seed::from_bytes(&[1; 32]));
    let proof = key.prove(Slot::new(77).unwrap());
    [&key.public_key().to_bytes()[..], &77u32.to_le_bytes(), &proof.to_bytes()].concat()
});

libfuzzer_sys::fuzz_target!(|edits: &[u8]| {
    let bytes = edited(&HONEST, edits);
    let Some((key, rest)) = bytes.split_at_checked(PublicKey::BYTES) else { return };
    let Some((slot, proof)) = number(rest) else { return };
    let (Ok(slot), Ok(parsed)) = (Slot::new(slot), Proof::from_bytes(proof)) else { return };
    assert_eq!(parsed.to_bytes(), proof);
    let accepted = PublicKey::from_bytes(key).unwrap().verify(slot, b"message", &parsed).is_ok();
    assert!(accepted == (bytes == *HONEST) || !HONEST.starts_with(key));
});
