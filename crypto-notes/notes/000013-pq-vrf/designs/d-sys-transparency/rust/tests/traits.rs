//! What the translation to Lean leaves out: trait implementations. Also that keys and proofs take fresh coins.

mod os;

use os::OsRng;
use rotatable_vrf::*;

const SIZE: KeySize = KeySize::Bits136;

fn flip_last(bytes: &[u8]) -> Vec<u8> {
    let mut copy = bytes.to_vec();
    *copy.last_mut().unwrap() ^= 0x80;
    copy
}

#[test]
fn values_that_differ_in_the_last_byte_are_unequal() -> Result<(), Error> {
    let secret = SecretKey::generate(SIZE, Parity::Odd, &mut OsRng)?;
    let public = secret.public_key();
    assert_eq!(*public, PublicKey::from_bytes(SIZE, &public.to_bytes())?);
    assert_ne!(
        *public,
        PublicKey::from_bytes(SIZE, &flip_last(&public.to_bytes()))?
    );
    assert_ne!(
        *public,
        PublicKey::from_bytes(KeySize::Bits128, &public.to_bytes())?
    );

    let label = secret.label("alice");
    let other = Label(flip_last(&label.0).try_into().unwrap());
    assert_ne!(label, other);
    assert_eq!(label.cmp(&other), label.0.cmp(&other.0));

    let proof = secret.prove_knowledge(&mut OsRng)?;
    assert_eq!(proof, KeyProof::from_bytes(SIZE, &proof.to_bytes())?);
    assert_ne!(
        proof,
        KeyProof::from_bytes(SIZE, &flip_last(&proof.to_bytes()))?
    );
    Ok(())
}

#[test]
fn clones_act_alike() -> Result<(), Error> {
    let secret = SecretKey::generate(SIZE, Parity::Even, &mut OsRng)?;
    let proof = secret.prove(&["alice"], &mut OsRng)?;
    let (public, copy) = (secret.public_key().clone(), proof.clone());
    assert_eq!(copy.to_bytes(), proof.to_bytes());
    assert_eq!(public.to_bytes(), secret.public_key().to_bytes());
    assert_eq!(public.verify(&["alice"], &copy)?, [secret.label("alice")]);
    Ok(())
}

/// All that a secret key shows is its public key.
#[test]
fn debug_shows_no_secret() -> Result<(), Error> {
    let secret = SecretKey::generate(SIZE, Parity::Even, &mut OsRng)?;
    let public = secret.public_key();
    assert_eq!(
        format!("{secret:?}"),
        format!("SecretKey {{ public: {public:?}, .. }}")
    );
    Ok(())
}

#[test]
fn too_many_inputs() -> Result<(), Error> {
    let secret = SecretKey::generate(SIZE, Parity::Even, &mut OsRng)?;
    let inputs = vec![""; DirectProof::MAX_LABELS + 1];
    let refused = secret.prove(&inputs, &mut OsRng);
    assert_eq!(refused, Err(Error::TooManyInputs));
    let bytes = vec![0; 3459 + 480 * inputs.len()];
    assert_eq!(DirectProof::from_bytes(SIZE, &bytes), Err(Error::BadLength));
    Ok(())
}

#[test]
fn the_largest_number_of_inputs_is_allowed() -> Result<(), Error> {
    struct Empty;
    impl CryptoRng for Empty {
        fn fill(&mut self, _: &mut [u8]) -> Result<(), Error> {
            Err(Error::Randomness(std::io::ErrorKind::Other))
        }
    }
    let secret = SecretKey::generate(SIZE, Parity::Even, &mut OsRng)?;
    let inputs = vec![""; DirectProof::MAX_LABELS];
    let stopped = secret.prove(&inputs, &mut Empty);
    assert!(matches!(stopped, Err(Error::Randomness(_))));
    DirectProof::from_bytes(SIZE, &vec![0; 3459 + 480 * inputs.len()]).map(drop)
}

#[test]
fn labels_hash_as_their_bytes() {
    let labels = [Label([0; 40]), Label([1; 40]), Label([0; 40])];
    assert_eq!(std::collections::HashSet::from(labels).len(), 2);
}

#[test]
fn errors_name_their_causes() {
    for (error, word) in [
        (Error::BadLength, "length"),
        (Error::InvalidProof, "invalid"),
        (Error::SameParity, "one odd key"),
        (Error::MixedKeySizes, "same size"),
        (Error::BadShard, "32768 to 1048576"),
        (Error::TooManyInputs, "65536"),
        (Error::NoChallenge, "counter"),
        (Error::Randomness(std::io::ErrorKind::Other), "random bytes"),
    ] {
        assert!(error.to_string().contains(word));
    }
}

#[test]
fn rotation_proofs_compare_by_their_bytes() -> Result<(), Error> {
    let bytes = vec![0; 71_494];
    let proof = RotationProof::from_bytes(SIZE, &bytes)?;
    assert_eq!(proof, proof.clone());
    assert_ne!(proof, RotationProof::from_bytes(SIZE, &flip_last(&bytes))?);
    Ok(())
}

/// Every position of 64 draws takes more than one value.
fn varies(draw: impl Fn() -> Result<Vec<u8>, Error>) -> Result<Vec<bool>, Error> {
    let draws = (0..64).map(|_| draw()).collect::<Result<Vec<_>, _>>()?;
    let differs = |i: usize| draws.iter().any(|bytes| bytes[i] != draws[0][i]);
    Ok((0..draws[0].len()).map(differs).collect())
}

#[test]
fn keys_and_proofs_are_fresh() -> Result<(), Error> {
    let key = || SecretKey::generate(SIZE, Parity::Odd, &mut OsRng);
    assert_eq!(varies(|| Ok(key()?.to_bytes()))?, vec![true; 33]);
    let (old_key, new_key) = (key()?, key()?.generate_next(&mut OsRng)?);
    assert_ne!(
        old_key.prove_knowledge(&mut OsRng)?,
        old_key.prove_knowledge(&mut OsRng)?
    );
    assert_ne!(
        old_key.prove(&["alice"], &mut OsRng)?,
        old_key.prove(&["alice"], &mut OsRng)?
    );
    let old = vec![old_key.label("alice"); Rotation::MIN_SHARD];
    let new = vec![new_key.label("alice"); Rotation::MIN_SHARD];
    let mut rotator = Rotator::new(&old_key, &new_key)?;
    assert_ne!(
        rotator.prove(&old, &new, &mut OsRng)?,
        rotator.prove(&old, &new, &mut OsRng)?
    );
    Ok(())
}

#[test]
fn the_next_key_has_the_other_parity() -> Result<(), Error> {
    for parity in [Parity::Even, Parity::Odd] {
        let next = SecretKey::generate(SIZE, parity, &mut OsRng)?.generate_next(&mut OsRng)?;
        assert_ne!(next.public_key().parity(), parity);
    }
    Ok(())
}
