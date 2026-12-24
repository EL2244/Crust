# An implementation of the KEM

A Rust crate with no dependencies. It needs Linux, a processor with AVX-512, and nightly Rust for `portable_simd`. We used rustc 1.99.0-nightly of 14 August 2026.

```rust
use constant_noise_kem::{encapsulate, SecretKey};

let secret_key = SecretKey::generate();
let (ciphertext, sent) = encapsulate(secret_key.public_key()).unwrap();
let received = secret_key.decapsulate(&ciphertext).unwrap();
assert_eq!(sent.as_bytes(), received.as_bytes());
```

    cargo run --release --example session   # one session, with its times and memory
    cargo test --release                    # quick tests, on toy parameters
    cargo test --release -- --ignored       # the paper's test vector, at full size

On one core of a busy server, key generation takes 0.3 seconds of processor time, encapsulation about 11 and decapsulation about 30. A session uses about 145 MB of memory. Any string of the right length costs a whole decapsulation.

## Where things are

| Path | Content |
|-|-|
| `src/kem.rs` | Gen, Enc, Encaps and Decaps, the hash chains, and the byte encodings |
| `src/compress/` | Compress and Expand (`mod.rs`), the band matrices (`band.rs`), and the tree |
| `src/code/` | Messages and encoding (`mod.rs`), and the decoder: scores, the rule for admissible ranks, and the list of candidates |
| `src/oblivious.rs` | Sorting networks, and reading a table at secret indices |
| `src/shake.rs` | SHAKE, eight calls at a time |
| `src/params.rs` | The parameters, and the toy set |

Equal keys say little about the decoder, since the message is nearly always the best candidate, while the failure bound counts on all of them. So one test rebuilds the whole list, on toy parameters, from scores and ranks that are computed directly. It shares the rule for admissible ranks with the decoder, and another test checks that this rule gives the paper's number of candidates.

## Secrets and timing

An attacker who learns *why* a ciphertext was rejected can recover the secret sets. The code is therefore written so that no branch or memory address depends on a secret. Decaps hashes every candidate, and encrypts the zero message if none has the tag. It reads the rows of the secret sets through a sorting network. The compression solves its linear systems without showing which equations they contain.

The compiler could undo this, so `sh trace/run.sh` tests the machine code. It instruments the assembly, runs the three algorithms on toy parameters for eight different secrets or altered ciphertexts, and checks that the jumps and addresses are the same, up to the final decision to accept. It passes with our compiler and the flags in `.cargo/config.toml`. It does not follow divisions, gathers, scatters, the masks of vector loads or the allocator, and timing itself has not been measured for this implementation. There is no protection against power analysis or faults. Secrets are erased from the heap and the stack after use, but not from registers.

A program that uses this crate must be built with the same flags, one of which stops the compiler from turning conditional moves into branches. Cargo does not read `.cargo/config.toml` for a dependency, and `RUSTFLAGS` overrides it. The test covers only release builds with `codegen-units = 1`, which that program must also set for itself.

## Adapting it

Any change to the compression, even to its tree or to the order in which it reads its coins, needs a new label in `src/params.rs`. Otherwise one matrix could be published with two different noises, and two noisy copies give away the sender's secrets.
