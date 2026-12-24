//! Exchanges, timing, known answers and failure counts.
use exchange::errors::{draw_lists, Lists};
use exchange::{keccak::Stream, kem::*, reed_solomon::decode, *};
use std::{collections::HashMap, fs::File, hint::black_box, io::Read, os::unix::net::UnixStream};
#[cfg(test)]
mod tests;

fn named(name: &str) -> Option<&'static Params> {
    [&FULL, &TOY].into_iter().find(|p| p.name == name)
}

fn urandom() -> File {
    File::open("/dev/urandom").expect("cannot open /dev/urandom")
}

fn random<const N: usize>() -> [u8; N] {
    let mut out = [0; N];
    urandom().read_exact(&mut out).expect("cannot read /dev/urandom");
    out
}

/// Processor time used so far, in milliseconds.
fn now() -> f64 {
    extern "C" {
        fn clock() -> std::ffi::c_long;
    }
    unsafe { clock() as f64 / 1000.0 }
}

struct Attempt {
    pk: Vec<u8>,
    ct: Vec<u8>,
    key: Vec<u8>,
    agreed: bool,
    times: [f64; 3],
}

fn attempt(p: &Params, recipient: &[u8; 96], sender: &[u8; 64]) -> Attempt {
    let t0 = now();
    let (pk, sk) = generate(p, recipient);
    let t1 = now();
    let (ct, key) = encapsulate(&PublicKey::parse(p, &pk).unwrap(), sender);
    let t2 = now();
    let got = decapsulate(sk, &ct).ok();
    assert!(got.as_ref().is_none_or(|got| *got == key), "the two keys differ");
    Attempt { pk, ct, key, agreed: got.is_some(), times: [t1 - t0, t2 - t1, now() - t2] }
}

fn time(p: &Params, runs: usize) {
    let all: Vec<_> = (0..runs).map(|_| attempt(p, &random(), &random()).times).collect();
    println!("{}: {} + {} bytes", p.name, p.public_key_bytes(), p.ciphertext_bytes());
    println!("processor milliseconds in {runs} attempts, least / median / most");
    for (i, step) in ["key generation", "encapsulation", "decapsulation"].iter().enumerate() {
        let mut t: Vec<f64> = all.iter().map(|times| times[i]).collect();
        t.sort_by(f64::total_cmp);
        println!("{step}: {:.0} / {:.0} / {:.0}", t[0], t[runs / 2], t[runs - 1]);
    }
}

/// Whole exchanges over a socket pair. Gives the number of attempts.
fn exchanges(p: &Params, runs: usize) -> usize {
    let one = |_| {
        let (mut a, mut b) = UnixStream::pair().unwrap();
        std::thread::scope(|s| {
            let sender = s.spawn(|| protocol::send(p, &mut b, &mut urandom()).unwrap());
            let (x, y) = (protocol::receive(p, &mut a, &mut urandom()).unwrap(), sender.join().unwrap());
            assert!(x.key == y.key && x.attempts == y.attempts);
            x.attempts
        })
    };
    (0..runs).map(one).sum()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn test_inputs(p: &Params, number: usize) -> ([u8; 96], [u8; 64]) {
    let bytes = Stream::new(format!("{} {number}", p.name).into_bytes()).bytes(224);
    (bytes[..96].try_into().unwrap(), bytes[160..].try_into().unwrap())
}

/// One line of KAT.txt (SPEC section 8).
fn known_answer(p: &Params, number: usize) -> String {
    let (recipient, sender) = test_inputs(p, number);
    let digest = |bytes: &[u8]| hex(&Stream::new(bytes.to_vec()).bytes(16));
    let a = attempt(p, &recipient, &sender);
    let outcome = if a.agreed { "agreed" } else { "restart" };
    format!("{} {number} {} {} {} {outcome}", p.name, digest(&a.pk), digest(&a.ct), hex(&a.key))
}

/// The recipient's entries z_ij, computed from both parties' errors. They do not depend on the matrix.
fn entries(p: &Params, secret: &[u32], recipient: &Lists, sender: &Lists) -> Vec<u32> {
    let mut out: Vec<u32> = (0..p.j * p.j).map(|x| Field::new(p.m).evaluate(secret, x as u32)).collect();
    let mut meets = HashMap::<usize, Vec<(usize, u32)>>::new();
    for (i, list) in recipient.iter().enumerate() {
        for &(position, v) in list {
            meets.entry((position + p.k) % (2 * p.k)).or_default().push((i, if position < p.k { Q - v } else { v }));
        }
    }
    for (j, list) in sender.iter().enumerate() {
        for (position, v) in list {
            for (i, u) in meets.get(position).into_iter().flatten() {
                out[i * p.j + j] = (out[i * p.j + j] + u * v) % Q;
            }
        }
    }
    out
}

/// The numbers of correct entries, and of incorrect entries that are not erased.
fn count(p: &Params, secret: &[u32], entries: &[u32]) -> (usize, usize) {
    let correct = (0..).zip(entries).filter(|&(x, &v)| Field::new(p.m).evaluate(secret, x) == v).count();
    (correct, entries.iter().filter(|&&v| v < p.m).count() - correct)
}

/// Simulates attempts without the matrix, and checks that decoding succeeds exactly when (correct) - (incorrect) >= K.
fn failures(p: &Params, runs: usize) {
    let coins = &mut Stream::new(random::<64>().to_vec());
    let (mut failed, mut all_correct, mut all_incorrect) = (0, 0, 0);
    for _ in 0..runs {
        let secret = p.polynomial(coins);
        let entries = entries(p, &secret, &draw_lists(p, coins), &draw_lists(p, coins));
        let ((correct, incorrect), (found, mask)) = (count(p, &secret, &entries), decode(p, &entries));
        let recovered = mask != 0 && found == secret;
        assert_eq!(recovered, correct >= incorrect + p.coefficients);
        failed += !recovered as usize;
        (all_correct, all_incorrect) = (all_correct + correct, all_incorrect + incorrect);
    }
    let mean = |n: usize| n as f64 / runs as f64;
    println!("{}: {failed} of {runs} attempts failed", p.name);
    println!("mean entries: {:.2} correct, {:.2} incorrect and not erased", mean(all_correct), mean(all_incorrect));
}

/// For tools/trace.sh. Runs one part on the secrets with this number, between two harmless signals that serve as marks.
fn trace(p: &Params, number: usize, part: &str) -> Option<()> {
    extern "C" {
        fn raise(signal: i32) -> i32;
    }
    fn marked<T>(work: impl FnOnce() -> T) -> T {
        const SIGWINCH: i32 = 28;
        unsafe { raise(SIGWINCH) };
        let out = black_box(black_box(work)());
        unsafe { raise(SIGWINCH) };
        out
    }
    let (mut recipient, sender) = test_inputs(p, number);
    recipient[..32].fill(0);
    match part {
        "attempt" => {
            let (_, accept) = marked(|| {
                let (pk, sk) = generate(p, &recipient);
                decapsulate_masked(sk, &encapsulate(&PublicKey::parse(p, &pk).unwrap(), &sender).0)
            });
            println!("accepted {}", accept != 0);
        }
        // A control, which leaks: one read at a secret address.
        "control" => drop(marked(|| sender[number % 64])),
        _ => return None,
    }
    Some(())
}

fn run(args: &[String]) -> Option<()> {
    let (p, n) = (named(args.get(2)?)?, args.get(3)?.parse().ok()?);
    match args[1].as_str() {
        "exchange" => println!("{}: {n} exchanges agreed in {} attempts", p.name, exchanges(p, n)),
        "time" if n > 0 => time(p, n),
        "failures" if n > 0 => failures(p, n),
        "answer" => println!("{}", known_answer(p, n)),
        "trace" => trace(p, n, args.get(4)?)?,
        _ => return None,
    }
    Some(())
}

fn main() {
    if run(&std::env::args().collect::<Vec<_>>()).is_none() {
        eprintln!("arguments: exchange|time|failures SET RUNS, or answer SET TEST_NUMBER");
        eprintln!("sets: {} {}", FULL.name, TOY.name);
        std::process::exit(2);
    }
}
