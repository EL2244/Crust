//! Prints the mean time of proving and the median time of the rest, as `lean.c` does.
//! Run it with `cargo run --release --example bench`.

use std::hint::black_box;
use std::time::{Duration, Instant};

use ascon_vrf::{BACKEND, Params, Proof, SecretKey};

/// Runs `operation` on `0..count`, and returns the results, the mean time and the median time.
fn time<T>(count: u32, mut operation: impl FnMut(u32) -> T) -> (Vec<T>, Duration, Duration) {
    let timed = |i| {
        let start = Instant::now();
        (black_box(operation(i)), start.elapsed())
    };
    let (results, mut times): (Vec<T>, Vec<Duration>) = (0..count).map(timed).unzip();
    times.sort();
    let mean = times.iter().sum::<Duration>() / count;
    (results, mean, times[times.len() / 2])
}

fn numbered<const N: usize>(i: u32) -> [u8; N] {
    let mut bytes = [0x5a; N];
    bytes[..4].copy_from_slice(&i.to_le_bytes());
    black_box(bytes)
}

fn main() {
    let key = SecretKey::from_bytes(&numbered(0));
    let (_, _, keygen) = time(5000, |i| SecretKey::from_bytes(&numbered(i)));
    let (_, _, evaluate) = time(5000, |i| key.evaluate(&numbered::<32>(i)));
    println!("Backend: {BACKEND}");
    println!("Key generation {keygen:.1?}, evaluation {evaluate:.1?}");

    // The proof of work takes a geometric time, so its mean needs many proofs.
    let (count, sets) = if BACKEND == "portable" {
        (100, 1)
    } else {
        (1000, 3)
    };
    for params in Params::ALL.into_iter().take(sets) {
        let (proofs, prove, _) = time(count, |i| {
            key.prove(params, &numbered::<32>(i)).1.to_bytes()
        });
        let (_, _, verify) = time(count, |i| {
            Proof::from_bytes(params, &proofs[i as usize])
                .and_then(|proof| key.public_key().verify(&numbered::<32>(i), &proof))
                .expect("an honest proof verifies")
        });
        let bytes = Proof::encoded_len(params);
        println!("{params:?}: {bytes} B, prove {prove:.2?}, verify {verify:.2?}");
    }
}
