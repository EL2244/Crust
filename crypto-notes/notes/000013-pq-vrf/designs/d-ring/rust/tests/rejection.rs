//! Altered proofs, other statements and malformed input.

mod common;

use std::sync::LazyLock;

use ascon_ring_vrf::{Error, Proof, PublicKey, RING_SIZE, Ring, SecretKey, Statement, Suite};
use common::{key, ring, test_array, test_bytes};

static RING: LazyLock<Ring> = LazyLock::new(ring);

/// The offsets at which the parts of a proof begin or end.
const BOUNDARIES: [usize; 11] = [
    0,
    40,
    56,
    GARBLED,
    2168,
    2232,
    2360,
    COMMITMENTS,
    CHALLENGE,
    4424,
    4428,
];
const GARBLED: usize = 1700;
const COMMITMENTS: usize = 4056;
const CHALLENGE: usize = 4408;

fn honest(suite: Suite, coins: usize) -> (Statement<'static>, [u8; Proof::BYTES]) {
    let statement = Statement {
        suite,
        ring: &RING,
        input: b"scope",
        message: b"message",
    };
    let bytes = key(777)
        .prove(&statement, &test_array(coins))
        .unwrap()
        .to_bytes();
    assert_eq!(check(&statement, &bytes), Ok(()));
    (statement, bytes)
}

fn check(statement: &Statement<'_>, bytes: &[u8]) -> Result<(), Error> {
    Proof::from_bytes(bytes)?.verify(statement).map(drop)
}

fn assert_flips_fail(suite: Suite, positions: impl Iterator<Item = usize>) {
    let (statement, bytes) = honest(suite, 5000);
    for position in positions {
        let mut altered = bytes;
        altered[position / 8] ^= 1 << (position % 8);
        assert!(check(&statement, &altered).is_err(), "bit {position}");
    }
}

#[test]
fn flips_in_each_part_fail() {
    for suite in [Suite::Aes, Suite::Shake] {
        let first_middle_last =
            |part: &[usize]| [8 * part[0], 4 * (part[0] + part[1]), 8 * part[1] - 1];
        assert_flips_fail(suite, BOUNDARIES.windows(2).flat_map(first_middle_last));
    }
}

#[test]
#[ignore = "checks 35,424 proofs"]
fn every_flip_fails_with_aes() {
    assert_flips_fail(Suite::Aes, 0..8 * Proof::BYTES);
}

#[test]
#[ignore = "checks 35,424 proofs"]
fn every_flip_fails_with_shake() {
    assert_flips_fail(Suite::Shake, 0..8 * Proof::BYTES);
}

#[test]
fn other_statements_fail() {
    let (_, bytes) = honest(Suite::Aes, 5000);
    let mut keys = RING.keys().to_vec();
    keys[500] = key(RING_SIZE).public_key();
    let other_ring = Ring::new(&keys).unwrap();
    for (suite, ring, input, message) in [
        (Suite::Shake, &*RING, "scope", "message"),
        (Suite::Aes, &other_ring, "scope", "message"),
        (Suite::Aes, &*RING, "Scope", "message"),
        (Suite::Aes, &*RING, "scope", "Message"),
        (Suite::Aes, &*RING, "scopem", "essage"),
    ] {
        let statement = Statement {
            suite,
            ring,
            input: input.as_bytes(),
            message: message.as_bytes(),
        };
        assert_eq!(check(&statement, &bytes), Err(Error::InvalidProof));
    }
}

#[test]
fn malformed_proofs_do_not_decode() {
    for len in [0, Proof::BYTES - 1, Proof::BYTES + 1] {
        assert_eq!(
            Proof::from_bytes(&vec![0; len]),
            Err(Error::ProofLength(len))
        );
    }

    let has_unused_slot =
        |bytes: &[u8; Proof::BYTES]| bytes[COMMITMENTS - 16..COMMITMENTS] == [0; 16];
    let bytes = (5000..)
        .map(|coins| honest(Suite::Aes, coins).1)
        .find(has_unused_slot)
        .unwrap();
    let is_unused = |slot: &usize| bytes[2360 + 16 * slot..][..16] == [0; 16];
    let first_unused = 2360 + 16 * (0..106).find(is_unused).unwrap();
    let spread_out: u128 = (0..11).map(|group| (186 * group) << (11 * group)).sum();
    let changes: [(&str, usize, &[u8]); 6] = [
        ("padded corrections", GARBLED - 1, &[0x02]),
        ("first unused seed", first_unused, &[1]),
        ("unused seed", COMMITMENTS - 1, &[1]),
        ("zero challenge", CHALLENGE, &[0; 16]),
        ("zero Δ", CHALLENGE, &(1_u128 << 121).to_le_bytes()),
        ("too many seeds", CHALLENGE, &spread_out.to_le_bytes()),
    ];
    for (name, offset, replacement) in changes {
        let mut altered = bytes;
        altered[offset..][..replacement.len()].copy_from_slice(replacement);
        assert_eq!(
            Proof::from_bytes(&altered),
            Err(Error::MalformedProof),
            "{name}"
        );
    }
}

#[test]
fn junk_fails_without_a_panic() {
    let (statement, _) = honest(Suite::Aes, 5000);
    for seed in 0..1000 {
        assert!(check(&statement, &test_bytes(seed, Proof::BYTES)).is_err());
    }
    // These are well formed, and hide the first or the last leaves.
    for challenge in [1, 1 << 120, u128::MAX] {
        let mut bytes = [0; Proof::BYTES];
        bytes[CHALLENGE..][..16].copy_from_slice(&challenge.to_le_bytes());
        assert_eq!(check(&statement, &bytes), Err(Error::InvalidProof));
    }
}

#[test]
fn outsiders_and_rings_of_other_sizes_are_errors() {
    let (statement, _) = honest(Suite::Aes, 5000);
    let proof = key(RING_SIZE).prove(&statement, &test_array(5000));
    assert_eq!(proof, Err(Error::NotInRing));
    assert_eq!(
        Ring::new(&RING.keys()[1..]).err(),
        Some(Error::RingSize(RING_SIZE - 1))
    );
    assert_eq!(
        Ring::new(&[RING.keys()[0]; RING_SIZE + 1]).err(),
        Some(Error::RingSize(RING_SIZE + 1))
    );
}

#[test]
fn a_key_one_bit_from_a_member_is_an_outsider() {
    for bit in 0..8 * PublicKey::BYTES {
        let mut bytes = key(7).public_key().to_bytes();
        bytes[bit / 8] ^= 1 << (bit % 8);
        let statement = Statement {
            suite: Suite::Aes,
            ring: &Ring::new(&[PublicKey::from_bytes(&bytes); RING_SIZE]).unwrap(),
            input: b"",
            message: b"",
        };
        let proof = key(7).prove(&statement, &test_array(5002));
        assert_eq!(proof, Err(Error::NotInRing));
    }
}

#[test]
fn equal_unused_seeds_do_not_cancel() {
    let mut bytes = [0; Proof::BYTES];
    bytes[CHALLENGE] = 1;
    assert!(Proof::from_bytes(&bytes).is_ok());
    bytes[COMMITMENTS - 1] = 1;
    bytes[COMMITMENTS - 17] = 1;
    assert_eq!(Proof::from_bytes(&bytes), Err(Error::MalformedProof));
}

#[test]
fn reencoded_keys_give_the_same_output_in_another_ring() {
    let secret = SecretKey::from_bytes(&key(7).to_bytes());
    let public = PublicKey::from_bytes(&key(7).public_key().to_bytes());
    let ring = &Ring::new(&[public; RING_SIZE]).unwrap();
    let statement = Statement {
        suite: Suite::Aes,
        ring,
        input: b"scope",
        message: b"",
    };
    let proof = secret.prove(&statement, &test_array(5001)).unwrap();
    let output = proof.verify(&statement);
    assert_eq!(output, Ok(key(7).evaluate(b"scope")));
}
