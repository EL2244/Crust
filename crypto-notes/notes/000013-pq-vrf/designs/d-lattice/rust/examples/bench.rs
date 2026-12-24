//! Times each operation, on the same keys and inputs as `driver time` in the C prototype.
//!
//! Usage: `cargo run --release --example bench [count]`

use std::error::Error;
use std::time::Instant;

use lattice_vrf::{BACKEND, Proof, PublicKey, SecretKey};

/// Durations in milliseconds.
#[derive(Default)]
struct Timings(Vec<f64>);

impl Timings {
    fn time<T>(&mut self, operation: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let result = operation();
        self.0.push(start.elapsed().as_secs_f64() * 1e3);
        result
    }

    fn report(mut self, name: &str) {
        self.0.sort_by(f64::total_cmp);
        let count = self.0.len();
        let mean = self.0.iter().sum::<f64>() / count as f64;
        let [least, median, high] = [0, 50, 99].map(|centile| self.0[count * centile / 100]);
        println!("{name} ms: mean {mean:.2}, median {median:.2}, least {least:.2}, 99th centile {high:.2}");
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let count: u32 = std::env::args().nth(1).map_or(Ok(100), |n| n.parse())?.max(1);
    let mut seed = std::array::from_fn(|i| i as u8);

    let start = Instant::now();
    SecretKey::from_seed(&seed);
    println!("{BACKEND} backend; first key, with the shared matrices, {:.1?}", start.elapsed());

    let [mut keygen, mut parse, mut evaluate, mut prove, mut verify] = <[Timings; 5]>::default();
    let mut total_bytes = 0;
    for i in 0..count {
        let input = i.to_le_bytes();
        seed[..4].copy_from_slice(&input);

        let secret = keygen.time(|| SecretKey::from_seed(&seed));
        let public = parse.time(|| PublicKey::from_bytes(secret.public_key().as_bytes()))?;
        let output = evaluate.time(|| secret.evaluate(&input));
        let proof = prove.time(|| secret.prove(&input, &[0; 32]))?.to_bytes();
        let verified = verify.time(|| public.verify(&input, &Proof::from_bytes(&proof)?))?;
        assert_eq!(verified, output);
        total_bytes += proof.len();
    }

    let mean_bytes = total_bytes as f64 / f64::from(count);
    println!("{count} proofs verified, each under its own key; mean {mean_bytes:.2} B");
    keygen.report("keygen");
    parse.report("parse");
    evaluate.report("evaluate");
    prove.report("prove");
    verify.report("verify");
    Ok(())
}
