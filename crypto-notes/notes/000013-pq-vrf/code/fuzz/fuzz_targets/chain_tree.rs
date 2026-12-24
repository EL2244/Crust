//! The chain tree's parsers and verifier, in both layouts.
#![no_main]

use std::sync::LazyLock;
use table_vrf::chain_tree::{Layout, Proof, PublicKey, SecretKey};
use table_vrf::{Seed, Slot};
use vrf_fuzz::{chosen, edited, number};

/// The key, the slot and the proof.
static HONEST: LazyLock<[(Layout, Vec<u8>); 2]> = LazyLock::new(|| {
    [Layout::Consecutive, Layout::Interleaved].map(|layout| {
        let mut key = SecretKey::generate(Seed::from_bytes(&[1; 32]), layout);
        let proof = key.prove(Slot::new(77).unwrap());
        (layout, [&key.public_key().to_bytes()[..], &77u32.to_le_bytes(), &proof.to_bytes()].concat())
    })
});

libfuzzer_sys::fuzz_target!(|input: &[u8]| {
    let ((layout, honest), edits) = chosen(&*HONEST, input);
    let bytes = edited(honest, edits);
    let Some((key, rest)) = bytes.split_at_checked(PublicKey::BYTES) else { return };
    let Some((slot, proof)) = number(rest) else { return };
    let (Ok(slot), Ok(parsed)) = (Slot::new(slot), Proof::from_bytes(proof)) else { return };
    assert_eq!(parsed.to_bytes(), proof);
    let accepted = PublicKey::from_bytes(key, *layout).unwrap().verify(slot, b"message", &parsed).is_ok();
    assert!(accepted == (bytes == *honest) || !honest.starts_with(key));
});
