//! The parsers and verifiers of rotation's proofs for a key and for labels, at both sizes of key.
#![no_main]

use rotatable_vrf::{DirectProof, KeyProof, KeySize, Parity, PublicKey, SecretKey};
use std::sync::LazyLock;
use vrf_fuzz::{Coins, chosen, edited};

const INPUTS: [&str; 2] = ["one", "two"];

/// The key and a proof, which carries labels if the flag is set.
static HONEST: LazyLock<Vec<(KeySize, bool, Vec<u8>)>> = LazyLock::new(|| {
    let mut coins = Coins::new();
    let mut honest = Vec::new();
    for size in [KeySize::Bits128, KeySize::Bits136] {
        let key = SecretKey::generate(size, Parity::Odd, &mut coins).unwrap();
        let public = key.public_key().to_bytes();
        honest.push((size, false, [&public[..], &key.prove_knowledge(&mut coins).unwrap().to_bytes()].concat()));
        honest.push((size, true, [&public[..], &key.prove(&INPUTS, &mut coins).unwrap().to_bytes()].concat()));
    }
    honest
});

libfuzzer_sys::fuzz_target!(|input: &[u8]| {
    let ((size, labels, honest), edits) = chosen(&HONEST, input);
    let bytes = edited(honest, edits);
    let Some((key, proof)) = bytes.split_at_checked(PublicKey::BYTES) else { return };
    let key = PublicKey::from_bytes(*size, key).unwrap();
    let (again, accepted) = if *labels {
        let Ok(parsed) = DirectProof::from_bytes(*size, proof) else { return };
        (parsed.to_bytes(), key.verify(&INPUTS, &parsed).is_ok())
    } else {
        let Ok(parsed) = KeyProof::from_bytes(*size, proof) else { return };
        (parsed.to_bytes(), key.verify_knowledge(&parsed).is_ok())
    };
    assert_eq!(again, proof);
    assert_eq!(accepted, bytes == *honest);
});
