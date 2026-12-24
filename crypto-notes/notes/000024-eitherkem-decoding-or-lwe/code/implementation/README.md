# EitherKEM in Rust

This library implements the three parameter sets that the paper specifies. It contains the LWE component and the combination, and calls [the ShannonKEM library](../../../000021-shannonkem-from-random-codes/code/implementation/README.md), its only dependency, for the rest. Both choose between AVX-512, AVX2 and portable code when they run.

```rust
use eitherkem::*;

fn main() -> Result<(), Error> {
    let options = Options { memory: Memory::BestEffort, ..Options::default() };
    let mut rng = SystemEntropy::new()?;
    let mut secret = core::array::from_fn(|i| i as u8); // stands for 48 long-term random bytes
    let hedge = Hedge::new(&mut secret, options.memory)?;

    let (sk, pk) = SecretKey::<EitherKem1>::generate(&hedge, &mut rng, options)?;
    let (ciphertext, key) = pk.encapsulate(&hedge, &mut rng, options)?;
    assert!(sk.decapsulate(&ciphertext, options)? == key);
    Ok(())
}
```

The *hedge* is the paper's hedging key: a secret of each party that is mixed into all of its randomness, in case the system's generator fails. Give it a different source.

## Running it

```text
cargo test --release -- --test-threads=1   # includes the test vectors
cargo bench -- 5 Avx512                    # times, beside those of ShannonKEM alone
second/check.py /tmp/second                # recomputes the vectors without Rust; needs numpy and gcc
tools/trace.py /tmp/trace                  # looks for branches and addresses that depend on a secret
```

Some tests lock more memory than an ordinary user may; setting `LOW_MEMLOCK=1` skips those parts.

We have run the library on x86-64 Linux, with the compiler named in `rust-toolchain.toml`. The example above, which is also a test, and the trace need an x86-64 processor. Without RDSEED, `SystemEntropy::new` fails, and `SystemEntropy::without_rdseed` takes its place. Constant time is a property of the compiled code, so run this trace and ShannonKEM's again after changing the compiler. A crate that uses this one needs the settings below, and the same again for `shannonkem`:

```toml
[profile.dev.package.eitherkem]
opt-level = 3
codegen-units = 1
overflow-checks = false
debug-assertions = false

[profile.release.package.eitherkem]
codegen-units = 1
```

## What the caller has to do

- Authenticate the whole public key, together with the two bytes `KemSet::IDS` that name its set.
- Confirm the shared key in the next layer. A bad ciphertext gives an unrelated key and no error, and a replayed one gives the same key again.
- Use the stored secret key (160 bytes) for nothing else. Its first 80 bytes are a complete ShannonKEM key, and a component that also decapsulates on its own no longer protects the shared key.
- Protect that key against writing as well as reading. Its check values detect accidents only. `restore` wipes its input, even on an error.
- Enforce the limits on the use of a key that the paper recommends, such as 2^20 ciphertexts. The library counts nothing.
- Allow locked memory (`ulimit -l`). By default a call fails if it cannot lock its secrets in RAM. The stack is wiped after each call but is not locked, so disable swap and core dumps.

## Finding your way

| Path | Contents |
|-|-|
| `src/keys.rs` | The parameter sets and the public interface, which runs the two components; start here |
| `src/scheme/combination.rs` | The hash that gives the shared key, and the randomness of the LWE component |
| `src/scheme/lwe.rs` | The LWE component: key pair, encapsulation, and decapsulation by encrypting again |
| `src/scheme/encryption.rs` | The matrix, the secret vectors and the arithmetic modulo 8191 |
| `src/scheme/selftest.rs` | A known-answer test that runs before first use |
| `src/sys/` | Locked memory and vector instructions: the library's only unsafe code |
| `second/` | A second implementation, in Python, and the shortest way to read the scheme |
| `vectors/` | The test vectors and their format |
