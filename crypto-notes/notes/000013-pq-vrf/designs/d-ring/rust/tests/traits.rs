//! The derived and written traits, which the Lean translation leaves out.

use std::collections::HashSet;

use ascon_ring_vrf::{Proof, PublicKey, RING_SIZE, Ring, SecretKey, Statement, Suite};

fn key(index: usize) -> SecretKey {
    let mut bytes = [0xa7; SecretKey::BYTES];
    bytes[..8].copy_from_slice(&(index as u64).to_le_bytes());
    SecretKey::from_bytes(&bytes)
}

#[test]
fn public_keys_that_differ_in_one_byte_are_unequal() {
    let bytes = key(0).public_key().to_bytes();
    let same = PublicKey::from_bytes(&bytes);
    assert_eq!(same, PublicKey::from_bytes(&bytes));
    for position in 0..PublicKey::BYTES {
        let mut other = bytes;
        other[position] ^= 0x80;
        let other = PublicKey::from_bytes(&other);
        assert_ne!(same, other);
        assert_eq!(HashSet::from([same, other, same]).len(), 2);
    }
}

#[test]
fn debug_shows_nothing_of_a_secret_key() {
    assert_eq!(format!("{:?}", key(1)), "SecretKey { .. }");
}

#[test]
fn clones_act_alike() {
    let keys: Vec<_> = (0..RING_SIZE).map(|i| key(i).public_key()).collect();
    let ring = Ring::new(&keys).unwrap();
    let (member, copy) = (key(5), ring.clone());
    let statement = |ring| Statement {
        suite: Suite::Shake,
        ring,
        input: b"input",
        message: b"message",
    };
    let coins = [3; ascon_ring_vrf::COIN_BYTES];
    let proof = member.prove(&statement(&ring), &coins).unwrap();
    let again = member.clone().prove(&statement(&copy), &coins);
    assert_eq!(Ok(&proof), again.as_ref());
    assert_eq!(proof.clone().to_bytes(), proof.to_bytes());
    assert_eq!(member.clone().to_bytes(), member.to_bytes());
    assert_eq!(
        proof.clone().verify(&statement(&copy)),
        Ok(member.evaluate(b"input"))
    );
    assert_ne!(member.evaluate(b"input"), member.evaluate(b"other"));

    for position in 0..Proof::BYTES {
        let mut bytes = proof.to_bytes();
        bytes[position] ^= 1;
        assert_ne!(Proof::from_bytes(&bytes), Ok(proof.clone()));
    }
}

#[test]
fn each_bit_of_a_secret_key_is_encoded() {
    assert_eq!(SecretKey::BYTES, 20);
    for bit in 0..8 * SecretKey::BYTES {
        let mut bytes = [0; SecretKey::BYTES];
        bytes[bit / 8] = 1 << (bit % 8);
        assert_eq!(SecretKey::from_bytes(&bytes).to_bytes(), bytes);
    }
}
