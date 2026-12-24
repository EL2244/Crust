//! The honest algorithm on false witnesses. Unlike an altered proof, which breaks
//! the chain of digests, these can be caught only by the constraints.

use std::array::from_fn;

use vrf_primitives::ascon::State;

use super::*;
use crate::function::Key;
use crate::oracle::{input_point, key_point};
use crate::ring::selector_bits;
use crate::{PublicKey, Ring};

const INPUT: &[u8] = b"scope";

fn key(index: usize) -> Key {
    let [k1, k2, k3, ..] = input_point(&index.to_le_bytes());
    Key {
        k1,
        k2,
        k3: k3 >> 32,
    }
}

fn public_keys() -> Vec<PublicKey> {
    (0..RING_SIZE)
        .map(|i| PublicKey(key(i).apply(&State(key_point())).0))
        .collect()
}

fn value(index: usize) -> Lanes {
    key(index).apply(&State(input_point(INPUT))).0
}

fn witness(index: usize) -> Witness {
    Witness::new(&key(index), INPUT, selector_bits(index))
}

fn accepted(keys: &[PublicKey], value: Lanes, witness: &Witness) -> bool {
    let statement = Statement {
        suite: Suite::Aes,
        ring: &Ring::new(keys).unwrap(),
        input: INPUT,
        message: b"",
    };
    let proof = prove(&statement, &value, witness, &from_fn(|i| i as u8));
    verify(&statement, &proof.unwrap())
}

fn xor(a: Lanes, b: Lanes) -> Lanes {
    State(a).xor(&State(b)).0
}

fn assert_flips_fail(positions: impl IntoIterator<Item = usize>) {
    let keys = public_keys();
    assert!(accepted(&keys, value(777), &witness(777)));
    for position in positions {
        let mut altered = witness(777);
        altered.0.0[position / 64] ^= 1 << (position % 64);
        assert!(!accepted(&keys, value(777), &altered), "bit {position}");
    }
}

#[test]
fn flips_in_each_part_of_the_witness_fail() {
    assert_flips_fail([0, 64, 128, 160, 224, 544, 864, 1184, 1185, 1194]);
}

#[test]
#[ignore = "makes 1,195 proofs"]
fn every_flip_of_the_witness_fails() {
    assert_flips_fail(0..WITNESS_BITS);
}

#[test]
fn every_lane_of_the_value_and_the_listed_key_is_checked() {
    for lane in 0..5 {
        let error = from_fn(|i| u64::from(i == lane) << 63);
        let mut keys = public_keys();
        assert!(!accepted(&keys, xor(value(500), error), &witness(500)));
        keys[500].0 = xor(keys[500].0, error);
        assert!(!accepted(&keys, value(500), &witness(500)));
    }
}

#[test]
fn a_selector_that_sums_three_keys_fails() {
    let mut keys = public_keys();
    keys[0].0 = xor(keys[0].0, xor(keys[1].0, keys[2].0));
    let witness = Witness::new(&key(0), INPUT, selector_bits(0) | 0b11);
    assert!(!accepted(&keys, value(0), &witness));
}

#[test]
fn a_repeated_key_selects_its_last_place() {
    let mut keys = public_keys();
    keys[900] = keys[3];
    let ring = Ring::new(&keys).unwrap();
    assert_eq!(ring.selector_for(&keys[3]), Ok(selector_bits(900)));
}

#[test]
fn spare_places_hold_the_last_member() {
    let in_spare_place = |index| {
        let witness = Witness::new(&key(index), INPUT, selector_bits(1151));
        accepted(&public_keys(), value(index), &witness)
    };
    assert!(in_spare_place(RING_SIZE - 1));
    assert!(!in_spare_place(RING_SIZE));
}
