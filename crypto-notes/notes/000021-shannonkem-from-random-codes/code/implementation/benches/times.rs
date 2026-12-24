//! Times the three sets on one thread: `cargo bench -- [keys] [Avx512 | Avx2 | Portable]`.
//! The sets take turns, so that a busy machine slows them alike.
#![forbid(unsafe_code)]
use shannonkem::*;

const STEPS: [&str; 4] = ["generate", "restore", "encapsulate", "decapsulate"];
const CIPHERTEXTS: usize = 4;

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
fn one_key<R: KemSet>(backend: Backend, times: &mut [Vec<f64>; 4]) {
    let o = Options { memory: Memory::BestEffort, backend, threads: 1 };
    let mut rng = SystemEntropy::without_rdseed();
    let hedge = Hedge::new(&mut core::array::from_fn(|i| i as u8), o.memory).unwrap();
    let (sk, pk) = timed(&mut times[0], || SecretKey::<R>::generate(&hedge, &mut rng, o));
    let sk = timed(&mut times[1], || SecretKey::<R>::restore(&mut sk.expose().to_vec(), o));
    for _ in 0..CIPHERTEXTS {
        let (ct, key) = timed(&mut times[2], || pk.encapsulate(&hedge, &mut rng, o));
        assert_eq!(timed(&mut times[3], || sk.decapsulate(&ct, o)).expose(), key.expose());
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
        let mut times: [[Vec<f64>; 4]; 3] = Default::default();
        for _ in 0..keys {
            one_key::<ShannonKem1>(backend, &mut times[0]);
            one_key::<ShannonKem3>(backend, &mut times[1]);
            one_key::<ShannonKem5>(backend, &mut times[2]);
        }
        for (level, times) in [1, 3, 5].into_iter().zip(times) {
            print!("ShannonKEM-{level}, {backend:?}, least (median) ms:");
            for (step, mut t) in STEPS.into_iter().zip(times) {
                t.sort_by(f64::total_cmp);
                print!("  {step} {:.0} ({:.0})", t[0], t[t.len() / 2]);
            }
            println!();
        }
    }
}
