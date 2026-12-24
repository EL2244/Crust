//! The public interface, on honest, tampered and malformed input.

use std::collections::HashSet;
use std::sync::LazyLock;

use lattice_vrf::{BACKEND, Error, Output, Proof, PublicKey, SecretKey};

const INPUT: &[u8] = b"input";
const BODY_BYTES: usize = 852;

/// The offsets of t₁, …, t₇ in a public key.
const LAYER_OFFSETS: [usize; 7] = [0, 11_520, 34_560, 89_856, 145_152, 200_448, 311_040];
const PRIME: u64 = (1 << 48) - 5 * (1 << 27) + 1;

static SECRET: LazyLock<SecretKey> = LazyLock::new(|| SecretKey::from_seed(&[1; 32]));
static PROOF: LazyLock<Vec<u8>> = LazyLock::new(|| SECRET.prove(INPUT, &[0; 32]).unwrap().to_bytes());

fn verify(key: &PublicKey, input: &[u8], proof: &[u8]) -> Result<Output, Error> {
    key.verify(input, &Proof::from_bytes(proof)?)
}

fn is_accepted(proof: &[u8]) -> bool {
    verify(SECRET.public_key(), INPUT, proof).is_ok()
}

#[test]
fn randomness_changes_the_proof_but_not_the_output() {
    let other = SECRET.prove(INPUT, &[1; 32]).unwrap().to_bytes();
    assert_ne!(other, *PROOF);
    for proof in [&other, &*PROOF] {
        assert_eq!(verify(SECRET.public_key(), INPUT, proof), Ok(SECRET.evaluate(INPUT)));
    }
}

#[test]
fn encodings_round_trip() {
    let key = SECRET.public_key();
    assert_eq!(PublicKey::from_bytes(key.as_bytes()).as_ref(), Ok(key));
    assert_eq!(Proof::from_bytes(&PROOF).unwrap().to_bytes(), *PROOF);
}

#[test]
fn keys_that_differ_in_one_byte_are_unequal() {
    for offset in [0, 8, 32, PublicKey::BYTES / 2, PublicKey::BYTES - 1] {
        let mut key = vec![0; PublicKey::BYTES];
        let zero = PublicKey::from_bytes(&key).unwrap();
        assert_eq!((zero == zero.clone(), zero != zero.clone()), (true, false));
        key[offset] = 1;
        let other = PublicKey::from_bytes(&key).unwrap();
        assert_eq!((other == zero, other != zero), (false, true));
    }
}

#[test]
fn printing_a_secret_key_shows_only_the_start_of_its_public_key() {
    let start = &SECRET.public_key().as_bytes()[..8];
    assert_eq!(format!("{:?}", *SECRET), format!("SecretKey {{ public: PublicKey({start:02x?}..), .. }}"));
}

#[test]
fn cloned_keys_act_alike() {
    let secret = SECRET.clone();
    assert_eq!(secret.prove(INPUT, &[0; 32]).unwrap().to_bytes(), *PROOF);
    assert_eq!(secret.evaluate(INPUT), SECRET.evaluate(INPUT));
    let public = SECRET.public_key().clone();
    assert_eq!(public.as_bytes(), SECRET.public_key().as_bytes());
    assert_eq!(verify(&public, INPUT, &PROOF), Ok(SECRET.evaluate(INPUT)));
}

#[test]
fn errors_have_distinct_messages() {
    use Error::*;
    let errors =
        [KeyLength, KeyRange, ProofLength, UnclearClaim, BodyEncoding, ChallengeMismatch, ProvingFailed];
    let messages: HashSet<_> = errors.iter().map(Error::to_string).collect();
    assert_eq!(messages.len(), errors.len());
}

#[test]
fn the_backend_is_named() {
    assert_eq!(BACKEND, "integer");
}

#[test]
fn a_proof_serves_only_its_own_input_and_key() {
    for input in [&b""[..], b"inpuT", b"input\0"] {
        assert_eq!(verify(SECRET.public_key(), input, &PROOF), Err(Error::ChallengeMismatch));
    }
    for offset in LAYER_OFFSETS {
        let mut key = SECRET.public_key().as_bytes().to_vec();
        key[offset] ^= 1;
        assert!(verify(&PublicKey::from_bytes(&key).unwrap(), INPUT, &PROOF).is_err());
    }
    assert!(verify(SecretKey::from_seed(&[2; 32]).public_key(), INPUT, &PROOF).is_err());
}

fn check_flips(bits: impl Iterator<Item = usize>) {
    for bit in bits {
        let mut proof = PROOF.clone();
        proof[bit / 8] ^= 1 << (bit % 8);
        assert!(!is_accepted(&proof), "bit {bit}");
    }
}

#[test]
fn every_flipped_bit_of_the_body_is_refused() {
    check_flips(0..8 * BODY_BYTES);
}

#[test]
fn every_flipped_bit_of_the_claim_is_refused() {
    check_flips(8 * BODY_BYTES..8 * PROOF.len());
}

#[test]
fn every_other_length_is_refused() {
    assert_eq!(Proof::MAX_BYTES, 951);
    for length in (0..Proof::MAX_BYTES + 10).filter(|&length| length != PROOF.len()) {
        let mut proof = PROOF.clone();
        proof.resize(length, 0x55);
        assert!(!is_accepted(&proof), "length {length}");

        let allowed = (BODY_BYTES + 1..=Proof::MAX_BYTES).contains(&length);
        assert_eq!(Proof::from_bytes(&proof) != Err(Error::ProofLength), allowed);
    }
}

#[test]
fn malformed_keys_are_refused() {
    for length in [0, PublicKey::BYTES - 1, PublicKey::BYTES + 1] {
        assert_eq!(PublicKey::from_bytes(&vec![0; length]), Err(Error::KeyLength));
    }
    for &offset in LAYER_OFFSETS[2..].iter().chain(&[PublicKey::BYTES - 6]) {
        for (coefficient, error) in [(PRIME - 1, None), (PRIME, Some(Error::KeyRange))] {
            let mut key = SECRET.public_key().as_bytes().to_vec();
            key[offset..][..6].copy_from_slice(&coefficient.to_le_bytes()[..6]);
            assert_eq!(PublicKey::from_bytes(&key).err(), error);
        }
    }
}

/// Tests run with overflow checks, so this also exercises the bounds on intermediate values.
#[test]
fn hostile_keys_and_bodies_are_refused_without_panicking() {
    let mut state = 1u64;
    let mut random_byte = || {
        state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        (state >> 56) as u8
    };

    let mut fully_expanded = 0;
    for (filler, coefficient) in [(0, 0), (0xaa, PRIME / 2), (0xff, PRIME - 1)] {
        let mut key = vec![filler; PublicKey::BYTES];
        for bytes in key[LAYER_OFFSETS[2]..].chunks_mut(6) {
            bytes.copy_from_slice(&coefficient.to_le_bytes()[..6]);
        }
        let key = PublicKey::from_bytes(&key).unwrap();

        // A body that is a small integer runs out early, so it passes the coder's check.
        for length in [0, 1, 60, 400, 700, BODY_BYTES] {
            for random in [false, true] {
                let mut proof = PROOF.clone();
                proof[..length].fill_with(|| if random { random_byte() } else { 0xff });
                proof[length..BODY_BYTES].fill(0);
                let error = verify(&key, INPUT, &proof).unwrap_err();
                fully_expanded += usize::from(error == Error::ChallengeMismatch);
            }
        }
    }
    assert!(fully_expanded >= 30);
}
