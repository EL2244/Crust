//! Prints median times on one core, as `c/run.py time` does. Proving includes
//! drawing the coins and encoding the proof, and verifying includes decoding it.

use std::fs::File;
use std::hint::black_box;
use std::io::Read;
use std::time::{Duration, Instant};

use ascon_ring_vrf::{Error, Proof, RING_SIZE, Ring, SecretKey, Statement, Suite};

const SAMPLES: usize = 101;

/// Bytes from `/dev/urandom`.
fn random_bytes<const N: usize>() -> [u8; N] {
    let mut bytes = [0; N];
    let mut file = File::open("/dev/urandom").unwrap();
    file.read_exact(&mut bytes).unwrap();
    bytes
}

/// Runs an operation on `0..samples`, prints its median time and returns its results.
fn time<T>(
    name: &str,
    samples: usize,
    operation: impl Fn(usize) -> Result<T, Error>,
) -> Result<Vec<T>, Error> {
    let timed = |i| {
        let start = Instant::now();
        Ok((black_box(operation(i)?), start.elapsed()))
    };
    let (results, mut times): (Vec<T>, Vec<Duration>) =
        (0..samples).map(timed).collect::<Result<_, _>>()?;
    times.sort();
    println!(
        "{name:<14}{:>10.4} ms",
        1e3 * times[samples / 2].as_secs_f64()
    );
    Ok(results)
}

fn main() -> Result<(), Error> {
    let pairs = time("keygen", RING_SIZE, |_| {
        let key = SecretKey::from_bytes(&random_bytes());
        Ok((key.public_key(), key))
    })?;
    let (public_keys, keys): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
    let ring = &time("ring", SAMPLES, |_| Ring::new(&public_keys))?[0];
    let (input, message) = (&[1; 32], &[2; 32]);
    let outputs = time("evaluate", RING_SIZE, |i| Ok(keys[i].evaluate(input)))?;

    for suite in [Suite::Aes, Suite::Shake] {
        let statement = Statement {
            suite,
            ring,
            input,
            message,
        };
        let proofs = time(&format!("prove {suite:?}"), SAMPLES, |i| {
            Ok(keys[i].prove(&statement, &random_bytes())?.to_bytes())
        })?;
        let verified = time(&format!("verify {suite:?}"), SAMPLES, |i| {
            Proof::from_bytes(&proofs[i])?.verify(&statement)
        })?;
        assert_eq!(verified, outputs[..SAMPLES]);
    }
    Ok(())
}
