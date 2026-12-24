//! The parser and the verifier of a rotation of the shortest shard.
#![no_main]

use rotatable_vrf::{KeySize, Label, Parity, Rotation, RotationProof, Rotator, SecretKey};
use std::sync::LazyLock;
use vrf_fuzz::{Coins, edited};

struct Honest {
    rotation: Rotation,
    old: Vec<Label>,
    new: Vec<Label>,
    /// The first new label and the proof.
    bytes: Vec<u8>,
}

static HONEST: LazyLock<Honest> = LazyLock::new(|| {
    let mut coins = Coins::new();
    let from = SecretKey::generate(KeySize::Bits136, Parity::Odd, &mut coins).unwrap();
    let to = from.generate_next(&mut coins).unwrap();
    let labels = |key: &SecretKey| Vec::from_iter((0..Rotation::MIN_SHARD).map(|i| key.label(i.to_le_bytes())));
    let (old, new) = (labels(&from), labels(&to));
    let proof = Rotator::new(&from, &to).unwrap().prove(&old, &new, &mut coins).unwrap();
    let rotation = Rotation::new(from.public_key(), to.public_key()).unwrap();
    Honest { rotation, bytes: [&new[0].0[..], &proof.to_bytes()].concat(), old, new }
});

libfuzzer_sys::fuzz_target!(|edits: &[u8]| {
    let bytes = edited(&HONEST.bytes, edits);
    let Some((label, proof)) = bytes.split_first_chunk() else { return };
    let Ok(parsed) = RotationProof::from_bytes(KeySize::Bits136, proof) else { return };
    assert_eq!(parsed.to_bytes(), proof);
    let mut new = HONEST.new.clone();
    new[0] = Label(*label);
    assert_eq!(HONEST.rotation.verify(&HONEST.old, &new, &parsed).is_ok(), bytes == HONEST.bytes);
});
