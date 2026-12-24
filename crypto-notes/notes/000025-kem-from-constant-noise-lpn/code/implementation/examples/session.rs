//! One session at full size, with the processor time of each step and the peak of memory.

use constant_noise_kem::{encapsulate, SecretKey};

/// Seconds of processor time so far, as Linux counts them in hundredths.
fn processor_time() -> f64 {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let user_and_system = stat.split(' ').skip(13).take(2);
    user_and_system.map(|ticks| ticks.parse::<f64>().unwrap()).sum::<f64>() / 100.0
}

/// The largest resident set so far, in millions of bytes. Linux counts it in units of 1024 bytes.
fn peak_memory() -> f64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let line = status.lines().find(|line| line.starts_with("VmHWM:")).unwrap();
    line.split_whitespace().nth(1).unwrap().parse::<f64>().unwrap() * 1024.0 / 1e6
}

fn timed<T>(name: &str, step: impl FnOnce() -> T) -> T {
    let start = processor_time();
    let result = step();
    println!("{name:8}{:5.1} s", processor_time() - start);
    result
}

fn main() {
    let secret_key = timed("Gen", SecretKey::generate);
    let (ciphertext, sent) = timed("Encaps", || encapsulate(secret_key.public_key())).unwrap();
    let received = timed("Decaps", || secret_key.decapsulate(&ciphertext)).unwrap();
    assert!(sent.as_bytes() == received.as_bytes());
    println!("public key {} bytes", secret_key.public_key().len());
    println!("ciphertext {} bytes", ciphertext.len());
    println!("peak memory {:.0} MB", peak_memory());
    println!("the shared keys agree");
}
