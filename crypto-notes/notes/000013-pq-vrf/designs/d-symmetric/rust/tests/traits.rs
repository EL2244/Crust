//! The derived and hand-written trait implementations of the public types.

use std::collections::HashSet;
use std::hash::{BuildHasher, RandomState};

use ascon_vrf::{Error, Params, Proof, PublicKey, SecretKey};

fn secret_key(last: u8) -> SecretKey {
    let mut bytes = [0xa5; SecretKey::BYTES];
    bytes[SecretKey::BYTES - 1] = last;
    SecretKey::from_bytes(&bytes)
}

#[test]
fn values_that_differ_in_the_last_byte_are_unequal() {
    let key = secret_key(1);
    let mut bytes = key.public_key().to_bytes();
    assert_eq!(PublicKey::from_bytes(&bytes), key.public_key());
    bytes[PublicKey::BYTES - 1] ^= 1;
    let other = PublicKey::from_bytes(&bytes);
    assert_ne!(other, key.public_key());
    assert_eq!(HashSet::from([other, key.public_key(), other]).len(), 2);

    let (output, proof) = key.prove(Params::Fast, b"input");
    let mut bytes = proof.to_bytes();
    assert_eq!(Proof::from_bytes(Params::Fast, &bytes), Ok(proof.clone()));
    *bytes.last_mut().unwrap() ^= 1;
    assert_ne!(Proof::from_bytes(Params::Fast, &bytes), Ok(proof));
    assert_eq!(output, key.evaluate(b"input"));
    assert_ne!(output, key.evaluate(b"other"));
}

#[test]
fn debug_shows_no_secret() {
    let key = secret_key(1);
    let shown = format!("SecretKey {{ public_key: {:?}, .. }}", key.public_key());
    assert_eq!(format!("{key:?}"), shown);
}

#[test]
fn a_clone_acts_alike() {
    let key = secret_key(2);
    let clone = key.clone();
    assert_eq!(clone.to_bytes(), key.to_bytes());
    assert_eq!(
        clone.prove(Params::Fast, b"input"),
        key.prove(Params::Fast, b"input")
    );
    assert_eq!(Params::default(), Params::Recommended);
}

#[test]
fn errors_show_their_reason() {
    let (expected, actual) = (56, 3);
    let error = PublicKey::try_from(&[0; 3][..]).unwrap_err();
    assert_eq!(error, Error::Length { expected, actual });
    assert_eq!(error.to_string(), "expected 56 bytes, got 3");
    let shown = Error::MalformedChallenge.to_string();
    assert_eq!(shown, "the proof's challenge is out of range");
    assert_eq!(Error::InvalidProof.to_string(), "the proof does not verify");
    assert!(std::error::Error::source(&error).is_none());
}

#[test]
fn errors_differ_in_each_field() {
    let length = |expected, actual| Error::Length { expected, actual };
    let all = [
        length(1, 2),
        length(2, 1),
        length(1, 1),
        length(2, 2),
        Error::MalformedChallenge,
        Error::InvalidProof,
    ];
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            assert_eq!(a == b, i == j);
        }
    }
}

#[test]
fn parameter_sets_and_keys_hash_apart() {
    let all = [Params::Recommended, Params::Fast, Params::Slow];
    assert_eq!(Params::ALL, all);
    let hasher = RandomState::new();
    assert_eq!(HashSet::from(all.map(|p| hasher.hash_one(p))).len(), 3);
    let keys = [0, 1].map(|last| {
        let mut bytes = [0; PublicKey::BYTES];
        bytes[PublicKey::BYTES - 1] = last;
        hasher.hash_one(PublicKey::from_bytes(&bytes))
    });
    assert_ne!(keys[0], keys[1]);
    assert_eq!((SecretKey::BYTES, PublicKey::BYTES), (33, 56));
}
