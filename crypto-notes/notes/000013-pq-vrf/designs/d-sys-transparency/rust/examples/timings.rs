//! Times each operation on one thread, with 136-bit keys and a shard of 2^18 labels.

#[path = "../tests/os/mod.rs"]
mod os;

use std::hint::black_box;
use std::time::Instant;

use os::OsRng;
use rotatable_vrf::{CryptoRng, Error, KeySize, Parity, Rotation, Rotator, SecretKey};

const ROWS: u32 = 1 << 18;

/// Prints the median time for each of `items` things, and returns one result.
fn time<T>(
    name: &str,
    runs: usize,
    items: u32,
    mut operation: impl FnMut() -> Result<T, Error>,
) -> Result<T, Error> {
    let warm_up = operation()?;
    let mut times = Vec::new();
    for _ in 0..runs {
        let start = Instant::now();
        black_box(operation()?);
        times.push(start.elapsed() / items);
    }
    times.sort();
    println!("{name:<40} {:>10.2?}", times[runs / 2]);
    Ok(warm_up)
}

fn main() -> Result<(), Error> {
    let odd = SecretKey::generate(KeySize::Bits136, Parity::Odd, &mut OsRng)?;
    let even = odd.generate_next(&mut OsRng)?;

    let inputs = ["alice/1", "alice/2", "alice/3"];
    let proof = time("prove three labels", 31, 1, || {
        odd.prove(&inputs, &mut OsRng)
    })?;
    time("verify three labels", 31, 1, || {
        odd.public_key().verify(&inputs, &proof)
    })?;

    let labels = |key: &SecretKey| {
        Ok(Vec::from_iter(
            (0..ROWS).map(|i| key.label(i.to_le_bytes())),
        ))
    };
    let old = time("label, odd", 5, ROWS, || labels(&odd))?;
    let new = time("label, even", 5, ROWS, || labels(&even))?;

    let mut rotator = Rotator::new(&odd, &even)?;
    for (name, rotator, labels) in [
        ("relabel, odd to even", &rotator, &old),
        ("relabel, even to odd", &Rotator::new(&even, &odd)?, &new),
    ] {
        time(name, 5, ROWS, || {
            Ok(Vec::from_iter(labels.iter().map(|y| rotator.relabel(y))))
        })?;
    }

    let rotation = time("build a rotation's circuit", 5, 1, || {
        Rotation::new(odd.public_key(), even.public_key())
    })?;
    let proof = time("prove a rotation, for each label", 5, ROWS, || {
        rotator.prove(&old, &new, &mut OsRng)
    })?;
    time("verify a rotation, for each label", 5, ROWS, || {
        rotation.verify(&old, &new, &proof)
    })
}
