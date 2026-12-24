//! Byte-for-byte agreement with the C prototype.

mod common;

use std::collections::HashMap;

use ascon_ring_vrf::{Proof, RING_SIZE, Statement, Suite};
use common::{key, ring, test_array, test_bytes};

fn records() -> impl Iterator<Item = (Suite, HashMap<&'static str, &'static str>)> {
    include_str!("vectors.txt").split("\n\n").map(|record| {
        let fields: HashMap<_, _> = record
            .lines()
            .map(|line| line.split_once('=').unwrap())
            .collect();
        match fields["suite"] {
            "aes" => (Suite::Aes, fields),
            "shake" => (Suite::Shake, fields),
            other => panic!("unknown suite {other}"),
        }
    })
}

fn hex(text: &str) -> Vec<u8> {
    let byte = |i| u8::from_str_radix(&text[i..i + 2], 16).unwrap();
    (0..text.len()).step_by(2).map(byte).collect()
}

#[test]
fn keys_outputs_and_proofs_match() {
    let ring = &ring();
    let cases: Vec<_> = records().filter(|(_, r)| r.contains_key("proof")).collect();
    assert_eq!(cases.len(), 8);
    for (suite, record) in cases {
        let key = key(record["member"].parse().unwrap());
        let (input, message) = (&hex(record["input"]), &hex(record["message"]));
        let statement = Statement {
            suite,
            ring,
            input,
            message,
        };
        assert_eq!(hex(record["public_key"]), key.public_key().to_bytes());
        assert_eq!(hex(record["output"]), key.evaluate(input).as_bytes());

        let coins = hex(record["coins"]).try_into().unwrap();
        let ours = key.prove(&statement, &coins).unwrap();
        assert_eq!(hex(record["proof"]), ours.to_bytes());

        let theirs = Proof::from_bytes(&hex(record["proof"])).unwrap();
        assert_eq!(theirs, ours);
        assert_eq!(theirs.verify(&statement), Ok(key.evaluate(input)));
    }
}

#[test]
#[ignore = "makes and verifies 2,048 proofs"]
fn proofs_by_all_members_match() {
    let ring = &ring();
    let cases: Vec<_> = records()
        .filter(|(_, r)| r.contains_key("xor_of_all_proofs"))
        .collect();
    assert_eq!(cases.len(), 2);
    for (suite, record) in cases {
        let mut total = [0; Proof::BYTES];
        for member in 0..RING_SIZE {
            let (key, input) = (key(member), &test_bytes(2000 + member, member));
            let statement = Statement {
                suite,
                ring,
                input,
                message: b"",
            };
            let proof = key.prove(&statement, &test_array(8000 + member)).unwrap();
            assert_eq!(proof.verify(&statement), Ok(key.evaluate(input)));
            for (sum, byte) in total.iter_mut().zip(proof.to_bytes()) {
                *sum ^= byte;
            }
        }
        assert_eq!(hex(record["xor_of_all_proofs"]), total);
    }
}
