//! Byte-for-byte agreement with `lean.c`. The vectors are written by `vectors/generate.py`.

use std::collections::HashMap;

use ascon_vrf::{Error, Params, Proof, PublicKey, SecretKey};

fn check(name: &str, params: Params, proof_len: usize) -> Result<(), Error> {
    let vectors: Vec<HashMap<_, _>> = include_str!("vectors/lean-c.txt")
        .split_terminator("\n\n")
        .map(|vector| {
            vector
                .lines()
                .filter_map(|line| line.split_once(" = "))
                .collect()
        })
        .filter(|vector: &HashMap<_, _>| vector["params"] == name)
        .collect();
    assert!(!vectors.is_empty());
    assert_eq!(Proof::encoded_len(params), proof_len);

    for vector in vectors {
        let [secret_key, public_key, input, output, proof] =
            ["secret_key", "public_key", "input", "output", "proof"]
                .map(|field| hex(vector[field]));

        let key = SecretKey::try_from(&secret_key[..])?;
        assert_eq!(key.to_bytes()[..], secret_key);
        assert_eq!(key.public_key().to_bytes()[..], public_key);
        assert_eq!(key.evaluate(&input).to_bytes()[..], output);

        let (our_output, our_proof) = key.prove(params, &input);
        assert_eq!(our_output.to_bytes()[..], output);
        assert_eq!(our_proof.to_bytes(), proof);

        let their_proof = Proof::from_bytes(params, &proof)?;
        let verified = PublicKey::try_from(&public_key[..])?.verify(&input, &their_proof)?;
        assert_eq!(verified, our_output);
    }
    Ok(())
}

fn hex(digits: &str) -> Vec<u8> {
    let byte = |i| u8::from_str_radix(&digits[i..i + 2], 16).unwrap();
    (0..digits.len()).step_by(2).map(byte).collect()
}

#[test]
fn recommended() -> Result<(), Error> {
    check("recommended", Params::Recommended, 3464)
}

#[test]
fn fast() -> Result<(), Error> {
    check("fast", Params::Fast, 4103)
}

#[test]
fn slow() -> Result<(), Error> {
    check("slow", Params::Slow, 3204)
}
