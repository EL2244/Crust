//! Tampered and malformed input gives an error.

use ascon_vrf::{Error, Output, Params, Proof, PublicKey, SecretKey};

const INPUT: &[u8] = b"an input";

fn secret_key() -> SecretKey {
    SecretKey::from_bytes(b"a seed, sixteen.a secret of 17 B.")
}

fn honest_proof(params: Params) -> Vec<u8> {
    let proof = secret_key().prove(params, INPUT).1.to_bytes();
    assert_eq!(verify(params, &proof), Ok(secret_key().evaluate(INPUT)));
    proof
}

fn verify(params: Params, proof: &[u8]) -> Result<Output, Error> {
    secret_key()
        .public_key()
        .verify(INPUT, &Proof::from_bytes(params, proof)?)
}

fn assert_flips_rejected(params: Params, bits: impl IntoIterator<Item = usize>) {
    let proof = honest_proof(params);
    for bit in bits {
        let mut tampered = proof.clone();
        tampered[bit / 8] ^= 1 << (bit % 8);
        assert!(verify(params, &tampered).is_err(), "bit {bit} is free");
    }
}

#[test]
fn a_flipped_bit_in_each_field() {
    let mut bits = Vec::new();
    let mut start = 0;
    for len in [40, 9 * 89, 12 * 39, 4 * 16, 8 * 16, 112 * 16, 9 * 17, 14, 4] {
        bits.extend([start, start + 4 * len, start + 8 * len - 1]);
        start += 8 * len;
    }
    assert_eq!(start, 8 * Proof::encoded_len(Params::Recommended));
    assert_flips_rejected(Params::Recommended, bits);
}

#[test]
#[ignore = "takes over a minute with AES-NI"]
fn every_flipped_bit() {
    for params in [Params::Recommended, Params::Fast] {
        assert_flips_rejected(params, 0..8 * Proof::encoded_len(params));
    }
}

#[test]
fn another_input() {
    let key = secret_key();
    for len in [0, 1, 32, 1000] {
        let input = vec![0; len];
        let (output, proof) = key.prove(Params::Fast, &input);
        assert_eq!(key.public_key().verify(&input, &proof), Ok(output));
        let longer = vec![0; len + 1];
        assert_eq!(
            key.public_key().verify(&longer, &proof),
            Err(Error::InvalidProof)
        );
    }
}

#[test]
fn another_public_key() {
    let (_, proof) = secret_key().prove(Params::Recommended, INPUT);
    // These are the ends of the seed, of p1 and of p2.
    for byte in [0, 15, 16, 35, 36, 55] {
        let mut key = secret_key().public_key().to_bytes();
        key[byte] ^= 1;
        assert_eq!(
            PublicKey::from_bytes(&key).verify(INPUT, &proof),
            Err(Error::InvalidProof)
        );
    }
}

#[test]
fn wrong_lengths() {
    let params = Params::Recommended;
    for actual in [0, 32, 34, 55, 57, 3204, 3463, 3465, 4103] {
        let bytes = &vec![1; actual][..];
        let error = |expected| Some(Error::Length { expected, actual });
        assert_eq!(Proof::from_bytes(params, bytes).err(), error(3464));
        assert_eq!(PublicKey::try_from(bytes).err(), error(56));
        assert_eq!(SecretKey::try_from(bytes).err(), error(33));
    }
}

#[test]
fn a_zero_challenge() {
    for params in Params::ALL {
        let zeros = vec![0; Proof::encoded_len(params)];
        assert_eq!(verify(params, &zeros), Err(Error::MalformedChallenge));
    }
}

#[test]
fn the_parser_takes_just_the_challenges_in_range() {
    for (params, bits) in Params::ALL.into_iter().zip([112usize, 117, 109]) {
        let (len, bytes) = (Proof::encoded_len(params), bits.div_ceil(8));
        let parse = |bit: Option<usize>| {
            let mut proof = vec![0; len];
            if let Some(bit) = bit {
                proof[len - 4 - bytes + bit / 8] = 1 << (bit % 8);
            }
            Proof::from_bytes(params, &proof).err()
        };
        assert_eq!(parse(None), Some(Error::MalformedChallenge));
        for bit in 0..8 * bytes {
            let expected = (bit >= bits).then_some(Error::MalformedChallenge);
            assert_eq!(parse(Some(bit)), expected);
        }
    }
}

#[test]
fn padding_bits_in_the_challenge() {
    let proof = honest_proof(Params::Fast);
    for bit in 117 % 8..8 {
        let mut padded = proof.clone();
        padded[proof.len() - 5] |= 1 << bit;
        assert_eq!(
            verify(Params::Fast, &padded),
            Err(Error::MalformedChallenge)
        );
    }
}

#[test]
fn junk_of_the_right_length() {
    for params in Params::ALL {
        for byte in [0x01, 0x15, 0xff] {
            assert!(verify(params, &vec![byte; Proof::encoded_len(params)]).is_err());
        }
    }
}
