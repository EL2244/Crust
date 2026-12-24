//! Byte-for-byte agreement with `ref.py` and `prover.c`, given the same coins.

mod vectors;

use rotatable_vrf::*;

const FILES: [(KeySize, &str); 2] = [
    (KeySize::Bits128, "key128.txt"),
    (KeySize::Bits136, "key136.txt"),
];

/// The predictable stream that `generate.py` gives the reference, with Knuth's MMIX constants.
struct TestRng(u64);

impl CryptoRng for TestRng {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
        for byte in bytes {
            self.0 = self.0.wrapping_mul(6364136223846793005);
            self.0 = self.0.wrapping_add(1442695040888963407);
            *byte = (self.0 >> 56) as u8;
        }
        Ok(())
    }
}

/// Checks some bytes against a vector, and returns the vector.
#[track_caller]
fn check(bytes: &[u8], file: &str, name: &str) -> Vec<u8> {
    let expected = vectors::read(file, name);
    assert!(bytes == expected, "{name} differs from {file}");
    expected
}

#[test]
fn keys_labels_and_direct_proofs() -> Result<(), Error> {
    let every_byte: Vec<u8> = (0..=255).collect();
    let inputs: [&[u8]; 3] = [b"alice@example.com", b"o'brien", &every_byte];

    for (size, file) in FILES {
        for (parity, prefix, seed) in [(Parity::Even, "even", 0), (Parity::Odd, "odd", 1)] {
            let check = |bytes: &[u8], name| check(bytes, file, &format!("{prefix}.{name}"));
            let rng = &mut TestRng(seed);

            let secret = SecretKey::generate(size, parity, rng)?;
            let bytes = check(&secret.public_key().to_bytes(), "public_key");
            let public = PublicKey::from_bytes(size, &bytes)?;
            assert_eq!(
                SecretKey::from_bytes(size, &secret.to_bytes())?.public_key(),
                &public
            );

            let bytes = check(&secret.prove_knowledge(rng)?.to_bytes(), "key_proof");
            public.verify_knowledge(&KeyProof::from_bytes(size, &bytes)?)?;

            let ours = secret.prove(&inputs, rng)?.to_bytes();
            let (labels, proof) = ours.split_at(inputs.len() * Label::BYTES);
            let bytes = [check(labels, "labels"), check(proof, "direct_proof")].concat();
            let proof = DirectProof::from_bytes(size, &bytes)?;
            assert_eq!(
                public.verify(&inputs, &proof)?,
                inputs.map(|x| secret.label(x))
            );
        }
    }
    Ok(())
}

#[test]
fn rotation_of_a_full_shard() -> Result<(), Error> {
    for (size, file) in FILES {
        let even = SecretKey::generate(size, Parity::Even, &mut TestRng(0))?;
        let odd = SecretKey::generate(size, Parity::Odd, &mut TestRng(1))?;
        let labels =
            |key: &SecretKey| Vec::from_iter((0..1_u32 << 18).map(|i| key.label(i.to_le_bytes())));

        // The statement orders the keys by parity, so both directions have the same proof.
        for (old_key, new_key) in [(&odd, &even), (&even, &odd)] {
            let (old, new) = (labels(old_key), labels(new_key));
            let mut rotator = Rotator::new(old_key, new_key)?;
            assert!(
                old.iter()
                    .zip(&new)
                    .all(|(old, new)| rotator.relabel(old) == *new)
            );

            let ours = rotator.prove(&old, &new, &mut TestRng(2))?.to_bytes();
            let proof = RotationProof::from_bytes(size, &check(&ours, file, "rotation_proof"))?;
            Rotation::new(old_key.public_key(), new_key.public_key())?
                .verify(&old, &new, &proof)?;
        }
    }
    Ok(())
}
