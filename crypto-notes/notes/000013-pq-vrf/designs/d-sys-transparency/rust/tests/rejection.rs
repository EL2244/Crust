//! Tampered proofs, false statements and malformed input.

mod os;

use os::OsRng;
use rotatable_vrf::*;

const SIZE: KeySize = KeySize::Bits136;
const INVALID: Result<(), Error> = Err(Error::InvalidProof);

fn key(parity: Parity) -> SecretKey {
    SecretKey::generate(SIZE, parity, &mut OsRng).unwrap()
}

fn labels(key: &SecretKey, count: usize) -> Vec<Label> {
    (0..count).map(|i| key.label(i.to_le_bytes())).collect()
}

/// The lengths of a proof's fields, from the corrections to the counter.
fn fields(witness_bits: usize, pads: usize) -> Vec<usize> {
    let (corrections, garbled) = (11 * witness_bits / 8, 39 * (12 + pads));
    vec![
        corrections,
        garbled,
        64,
        16 * pads,
        128,
        1696,
        352,
        16,
        16,
        4,
    ]
}

/// Copies of an encoding, each with one bit flipped at the start, middle or end of a field.
fn tampered(bytes: &[u8], fields: &[usize]) -> Vec<Vec<u8>> {
    let (mut copies, mut start) = (Vec::new(), 0);
    for bits in fields.iter().map(|len| 8 * len).filter(|&bits| bits > 0) {
        for bit in [start, start + bits / 2, start + bits - 1] {
            let mut copy = bytes.to_vec();
            copy[bit / 8] ^= 1 << (bit % 8);
            copies.push(copy);
        }
        start += bits;
    }
    assert_eq!(start, 8 * bytes.len());
    copies
}

#[test]
fn key_proofs() -> Result<(), Error> {
    let secret = key(Parity::Even);
    let proof = secret.prove_knowledge(&mut OsRng)?;
    secret.public_key().verify_knowledge(&proof)?;
    assert_eq!(
        key(Parity::Even).public_key().verify_knowledge(&proof),
        INVALID
    );
    for bytes in tampered(&proof.to_bytes(), &fields(520, 0)) {
        let proof = KeyProof::from_bytes(SIZE, &bytes)?;
        assert_eq!(secret.public_key().verify_knowledge(&proof), INVALID);
    }
    Ok(())
}

#[test]
fn direct_proofs() -> Result<(), Error> {
    let secret = key(Parity::Odd);
    let public = secret.public_key();
    let inputs = ["alice", "bob"];
    let proof = secret.prove(&inputs, &mut OsRng)?;
    public.verify(&inputs, &proof)?;

    let fields = [vec![Label::BYTES; 2], fields(520 + 2 * 320, 0)].concat();
    for bytes in tampered(&proof.to_bytes(), &fields) {
        let proof = DirectProof::from_bytes(SIZE, &bytes)?;
        assert_eq!(public.verify(&inputs, &proof).map(drop), INVALID);
    }

    let other_inputs: [&[&str]; 4] = [
        &["alice", "eve"],
        &["bob", "alice"],
        &["alice"],
        &["alice", "bob", "eve"],
    ];
    for inputs in other_inputs {
        assert_eq!(public.verify(inputs, &proof).map(drop), INVALID);
    }

    let mut other_parity = public.to_bytes();
    other_parity[0] ^= 1;
    for other in [
        key(Parity::Odd).public_key().clone(),
        PublicKey::from_bytes(SIZE, &other_parity)?,
        PublicKey::from_bytes(KeySize::Bits128, &public.to_bytes())?,
    ] {
        assert_eq!(other.verify(&inputs, &proof).map(drop), INVALID);
    }
    Ok(())
}

#[test]
fn rotation_proofs() -> Result<(), Error> {
    let (old_key, new_key) = (key(Parity::Odd), key(Parity::Even));
    let [old, new] = [&old_key, &new_key].map(|key| labels(key, Rotation::MIN_SHARD));
    let mut rotator = Rotator::new(&old_key, &new_key)?;
    let rotation = Rotation::new(old_key.public_key(), new_key.public_key())?;
    let proof = rotator.prove(&old, &new, &mut OsRng)?;
    rotation.verify(&old, &new, &proof)?;

    for bytes in tampered(&proof.to_bytes(), &fields(2 * 520, 1224)) {
        let proof = RotationProof::from_bytes(SIZE, &bytes)?;
        assert_eq!(rotation.verify(&old, &new, &proof), INVALID);
    }

    let other = Rotation::new(old_key.public_key(), key(Parity::Even).public_key())?;
    assert_eq!(other.verify(&old, &new, &proof), INVALID);
    assert_eq!(rotation.verify(&new, &old, &proof), INVALID);
    assert_eq!(
        rotation.verify(&old.repeat(2), &new.repeat(2), &proof),
        INVALID
    );

    // A false list fails with the old proof, and also when the prover is run on it.
    let (mut wrong_bit, mut swapped) = (new.clone(), new);
    wrong_bit[Rotation::MIN_SHARD - 1].0[39] ^= 0x80;
    swapped.swap(5, 600);
    for false_list in [wrong_bit, swapped] {
        assert_eq!(rotation.verify(&old, &false_list, &proof), INVALID);
        let proof = rotator.prove(&old, &false_list, &mut OsRng)?;
        assert_eq!(rotation.verify(&old, &false_list, &proof), INVALID);
    }
    Ok(())
}

/// Only powers of two within the limits are shards.
#[test]
fn unsupported_shards() -> Result<(), Error> {
    let (old_key, new_key) = (key(Parity::Even), key(Parity::Odd));
    let mut rotator = Rotator::new(&old_key, &new_key)?;
    let rotation = Rotation::new(old_key.public_key(), new_key.public_key())?;
    let proof = RotationProof::from_bytes(SIZE, &vec![0; 79_414])?;

    let (min, max) = (Rotation::MIN_SHARD, Rotation::MAX_SHARD);
    for lengths in [
        [0; 2],
        [min / 2; 2],
        [min + 512; 2],
        [2 * max; 2],
        [min, 2 * min],
        [2 * min, min],
    ] {
        let [old, new] = lengths.map(|len| vec![Label([0; 40]); len]);
        assert_eq!(rotator.prove(&old, &new, &mut OsRng), Err(Error::BadShard));
        assert_eq!(rotation.verify(&old, &new, &proof), Err(Error::BadShard));
    }
    Ok(())
}

#[test]
fn mismatched_keys() -> Result<(), Error> {
    let error = |a: SecretKey, b: SecretKey| Rotation::new(a.public_key(), b.public_key()).err();
    for parity in [Parity::Even, Parity::Odd] {
        assert_eq!(error(key(parity), key(parity)), Some(Error::SameParity));
    }
    let short = SecretKey::generate(KeySize::Bits128, Parity::Odd, &mut OsRng)?;
    assert_eq!(error(short, key(Parity::Even)), Some(Error::MixedKeySizes));
    let short = SecretKey::generate(KeySize::Bits128, Parity::Odd, &mut OsRng)?;
    assert_eq!(error(key(Parity::Even), short), Some(Error::MixedKeySizes));
    Ok(())
}

/// A proof made with 128-bit keys fails under the same public keys read as 136-bit ones.
#[test]
fn a_rotation_proof_for_shorter_keys() -> Result<(), Error> {
    let old_key = SecretKey::generate(KeySize::Bits128, Parity::Odd, &mut OsRng)?;
    let new_key = old_key.generate_next(&mut OsRng)?;
    let [old, new] = [&old_key, &new_key].map(|key| labels(key, Rotation::MIN_SHARD));
    let proof = Rotator::new(&old_key, &new_key)?.prove(&old, &new, &mut OsRng)?;
    let longer = |key: &SecretKey| PublicKey::from_bytes(SIZE, &key.public_key().to_bytes());
    let rotation = Rotation::new(&longer(&old_key)?, &longer(&new_key)?)?;
    assert_eq!(rotation.verify(&old, &new, &proof), INVALID);
    Ok(())
}

#[test]
fn only_exact_lengths_decode() {
    fn lengths<T>(decode: fn(KeySize, &[u8]) -> Result<T, Error>, limit: usize) -> Vec<usize> {
        let bytes = vec![0; limit];
        (0..limit)
            .filter(|&len| decode(SIZE, &bytes[..len]).is_ok())
            .collect()
    }
    assert_eq!(lengths(SecretKey::from_bytes, 100), [33]);
    assert_eq!(lengths(PublicKey::from_bytes, 100), [56]);
    assert_eq!(lengths(KeyProof::from_bytes, 5000), [3459]);
    assert_eq!(
        lengths(DirectProof::from_bytes, 5000),
        [3459, 3939, 4419, 4899]
    );
    assert_eq!(
        lengths(RotationProof::from_bytes, 100_000),
        [71_494, 74_134, 76_774, 79_414, 82_054, 84_694]
    );
}

/// The first has Δ = 0, and most of the random ones open too many seeds.
#[test]
fn junk_proofs() -> Result<(), Error> {
    let secret = key(Parity::Even);
    let mut junk = vec![vec![0; 3459]; 100];
    junk[1].fill(0xff);
    junk[2..]
        .iter_mut()
        .try_for_each(|bytes| OsRng.fill(bytes))?;
    for bytes in junk {
        let proof = KeyProof::from_bytes(SIZE, &bytes)?;
        assert_eq!(secret.public_key().verify_knowledge(&proof), INVALID);
    }
    Ok(())
}
