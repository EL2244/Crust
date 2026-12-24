# ShannonKEM in Rust

This library implements the three parameter sets of the paper, whose Part II is the specification. It has no dependencies, and it chooses between AVX-512, AVX2 and portable code when it runs.

```rust
use shannonkem::*;

fn main() -> Result<(), Error> {
    // BestEffort lets this example run without locked memory. The default insists on it.
    let options = Options { memory: Memory::BestEffort, ..Options::default() };
    let mut rng = SystemEntropy::new()?;
    let mut secret = core::array::from_fn(|i| i as u8); // stands for 48 long-term random bytes
    let hedge = Hedge::new(&mut secret, options.memory)?;

    let (sk, pk) = SecretKey::<ShannonKem1>::generate(&hedge, &mut rng, options)?;
    let (ciphertext, key) = pk.encapsulate(&hedge, &mut rng, options)?;
    assert_eq!(sk.decapsulate(&ciphertext, options)?.expose(), key.expose());
    Ok(())
}
```

The *hedge* is a secret of each party that is mixed into all of its randomness, in case the system's generator fails. Give it a different source.

## Running it

```text
cargo test --release                   # add "-- --include-ignored" for levels 3 and 5 in portable code
cargo bench -- 12 Avx512               # the times in the paper
cargo bench -- 12                      # the same with AVX2 and portable code as well, for the ratios; about 50 minutes; benches/ratios.out
tools/trace.py /tmp/trace              # looks for branches and addresses that depend on a secret
```

We have run it on x86-64 Linux, with the compiler named in `rust-toolchain.toml`. The example above, which is also a test, and the trace need an x86-64 processor. Without RDSEED, `SystemEntropy::new` fails, and `SystemEntropy::without_rdseed` takes its place. Constant time is a property of the compiled code, so run the trace again after changing the compiler. A crate that uses this one has to optimize it in debug builds too:

```toml
[profile.dev.package.shannonkem]
opt-level = 3
overflow-checks = false
debug-assertions = false

[profile.release.package.shannonkem]
codegen-units = 1
```

## What the caller has to do

- Authenticate the whole public key, together with the byte `KemSet::ID` that names its set.
- Confirm the shared key in the next layer. A bad ciphertext gives an unrelated key and no error, and a replayed one gives the same key again.
- Use the salt, which is the first 32 bytes of the ciphertext, together with the shared key, so that one guess of a key cannot be tested against many messages.
- Protect the stored secret key (80 bytes) against writing as well as reading. Its check value detects accidents only. `restore` wipes its input, even on an error.
- Enforce the limits on the use of a key that the paper recommends, such as 2^20 ciphertexts. The library counts nothing.
- Allow locked memory. By default a call fails if it cannot lock its secrets in RAM, which takes up to 7, 11 and 18 MiB at the three levels with four threads (`ulimit -l`). The stack is wiped after each call but is not locked, so disable swap and core dumps.

## Finding your way

| Path | Contents |
|-|-|
| `src/keys.rs` | The parameter sets and the public interface |
| `src/scheme/kem.rs` | Key generation, encapsulation and decapsulation; start here |
| `src/scheme/sample.rs`, `matrix.rs` | The secret vectors and the public matrix |
| `src/scheme/products.rs`, `gather.rs`, `route.rs` | Multiplying the two without revealing where the ones are |
| `src/scheme/code.rs`, `code/` | The message code and its decoder |
| `src/sys/` | Locked memory, threads and vector instructions: the library's only unsafe code |
| `second/` | A second implementation, in C, which makes the test vectors |
| `vectors/` | The test vectors and their format |

The source has short names for some things in the paper. A *word* is a secret vector (in the decoder, a codeword), and a *place* is a position in it. A *cell* is a bit of γ, except in `gather.rs`, where it is a piece of a column of the matrix. In the message code a *row* is an inner block, a *column* a component, a *score* a metric and a *pad* a tie-breaking value. A *try* is a candidate for the secret key, and the *trial* is the pairwise consistency test.
