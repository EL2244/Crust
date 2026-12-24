//! Times the three sets on one thread, each beside ShannonKEM alone: `cargo bench -- [keys] [Avx512 | Avx2 | Portable]`.
//! The two schemes take turns, so that a busy machine slows them alike.
#![forbid(unsafe_code)]
use eitherkem::*;

const STEPS: [&str; 4] = ["generate", "restore", "encapsulate", "decapsulate"];
const CIPHERTEXTS: usize = 8;

/// Milliseconds that this thread has spent on a processor (Linux), or of wall time elsewhere.
fn now() -> f64 {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    std::thread::yield_now();
    let t = std::fs::read_to_string("/proc/thread-self/schedstat").ok().and_then(|s| s.split(' ').next()?.parse::<f64>().ok());
    t.map_or_else(|| START.get_or_init(std::time::Instant::now).elapsed().as_secs_f64() * 1e3, |ns| ns / 1e6)
}
fn timed<T>(times: &mut Vec<f64>, f: impl FnOnce() -> Result<T, Error>) -> T {
    let start = now();
    let result = f().unwrap();
    times.push(now() - start);
    result
}
fn one_set<R: KemSet, F: shannonkem::KemSet>(level: u8, backend: Backend, keys: usize) {
    let o = Options { memory: Memory::BestEffort, backend, threads: 1 };
    let (rng, bytes) = (&mut SystemEntropy::without_rdseed(), |x: u8| core::array::from_fn(|i| x ^ i as u8));
    let (hedge1, hedge) = (shannonkem::Hedge::new(&mut bytes(1), o.memory).unwrap(), Hedge::<R>::new(&mut bytes(2), o.memory).unwrap());
    let (mut both, mut alone): ([Vec<f64>; 4], [Vec<f64>; 4]) = Default::default();
    for _ in 0..keys {
        let (sk1, pk1) = timed(&mut alone[0], || shannonkem::SecretKey::<F>::generate(&hedge1, rng, o));
        let (sk, pk) = timed(&mut both[0], || SecretKey::<R>::generate(&hedge, rng, o));
        timed(&mut alone[1], || shannonkem::SecretKey::<F>::restore(&mut sk1.expose().to_vec(), o));
        timed(&mut both[1], || SecretKey::<R>::restore(R::IDS, &mut sk.expose().to_vec(), o));
        for _ in 0..CIPHERTEXTS {
            let (ct1, _) = timed(&mut alone[2], || pk1.encapsulate(&hedge1, rng, o));
            let (ct, key) = timed(&mut both[2], || pk.encapsulate(&hedge, rng, o));
            timed(&mut alone[3], || sk1.decapsulate(&ct1, o));
            assert!(timed(&mut both[3], || sk.decapsulate(&ct, o)) == key);
        }
    }
    for (name, times) in [("EitherKEM", both), ("ShannonKEM", alone)] {
        print!("{name:>10}-{level}, {backend:?}, least (median) ms:");
        for (step, mut t) in STEPS.into_iter().zip(times) {
            t.sort_by(f64::total_cmp);
            print!("  {step} {:.0} ({:.0})", t[0], t[t.len() / 2]);
        }
        println!();
    }
}
fn main() {
    let args: Vec<String> = std::env::args().skip(1).filter(|a| !a.starts_with('-')).collect();
    let keys = args.first().map_or(5, |x| x.parse::<std::num::NonZeroUsize>().expect("the number of keys, at least 1").get());
    let runs = |b: Backend| b.resolve() == b && args.get(1).is_none_or(|x| format!("{b:?}") == *x);
    assert!([Backend::Avx512, Backend::Avx2, Backend::Portable].into_iter().any(runs), "no such back end on this processor");
    for backend in [Backend::Avx512, Backend::Avx2, Backend::Portable] {
        if !runs(backend) {
            continue;
        }
        one_set::<EitherKem1, shannonkem::ShannonKem1>(1, backend, keys);
        one_set::<EitherKem3, shannonkem::ShannonKem3>(3, backend, keys);
        one_set::<EitherKem5, shannonkem::ShannonKem5>(5, backend, keys);
    }
}
