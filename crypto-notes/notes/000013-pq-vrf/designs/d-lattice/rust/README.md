# The lattice VRF in Rust

The lattice VRF is a post-quantum VRF from module-LWE. Its proofs are 886 bytes on average and at most 951, and its public key is 323 kB. This crate implements it at NIST category 1 according to [SPEC.md](../SPEC.md), covering key generation, evaluation, proving and verification. Its only dependency is [vrf-primitives](../../../code/primitives/README.md), which provides SHAKE128 and the erasure of keys. The crate's own source forbids unsafe code and uses no nightly features. [The design's README](../README.md) explains the scheme, and src/lib.rs maps each section of the specification to a module. A good place to start reading is the function `attempt` in src/prove.rs, which makes one try at a proof.

```rust
let secret = SecretKey::from_seed(&seed);
let proof = secret.prove(b"input", &randomness)?;
let output = secret.public_key().verify(b"input", &proof)?;
assert_eq!(output, secret.evaluate(b"input"));
```

The output is a hash of a few rounded inner products between a secret vector and vectors hashed from the public key and the input. A proof is a *body* of fixed length followed by a *claim*, which gives as many leading binary digits of those products as are needed to settle the rounding. The body holds one *response*, a pair (c, z) of a polynomial c and a vector z of polynomials, all with small coefficients, together with hints that let the verifier repeat some of the prover's roundings. An entropy *coder* packs these into the body. With the public key the verifier expands the response into 128 longer ones, each of which tests the claim.

The prover makes *attempts* until one succeeds ([SPEC.md, section 7](../SPEC.md#7-proving)). An attempt uses a discrete Gaussian *sampler* to draw a *state*, which is a response with masks for the roundings that have hints, and hashes the claim and the leading digits of the tests on the state's expansion to a challenge of 128 bits. It then *walks*: for each set bit of the challenge it adds a secret step to the state, subtracts it or drops the attempt, with *odds* that keep the state Gaussian. The attempt is also dropped if c or z exceeds its bound, if a *guard* finds an unmasked rounding too near a boundary, or if the result cannot be coded into the body.

## Running it

```sh
cargo test                                 # about a minute
cargo run --release --example bench 60
```

Like our C prototype ([vrf.c](../vrf.c)), the crate does all its arithmetic in integers.

## What the tests check

- The crate reproduces every category 1 field of [vectors.json](../vectors.json) and [more_vectors.json](../cleanroom/more_vectors.json), which are copied into vectors/. These comprise the public tables of the sampler and the coder, the matrices that all keys share, the key, the intermediate values, 21 proofs together with the step at which each earlier attempt was dropped, and nine proofs that an honest prover would not make, each with the output or refusal that a verifier must give.
- The tables in src/tables.rs follow from their formulas, apart from the frequencies of hints, which SPEC.md lists. Ring products agree with the schoolbook method on random and extreme inputs. At 138 points, the odds of the walk differ by at most 2^-120 from those of the Python reference, [ref.py](../ref.py), which [vectors/odds.py](vectors/odds.py) prints.
- The verifier rejects every single-bit change and every truncation of one proof. It rejects extended proofs, wrong inputs, altered or malformed keys, and bodies overwritten with random or extreme bytes as well, and does not panic on any of them.
- Unit tests cover edge cases that complete runs seldom reach: long inputs, the end of a stream of hash output, the bounds on c and z, the checks of the guard, the thresholds with which the sampler compares its random numbers, and a body in which the coder has no room for another symbol. A printed secret key does not reveal its seed, and an erased one holds zeros.
- [The record of mutants](../../../results/mutants-lattice.txt) counts the small changes to the source that the tests refuse; [the list of survivors](../../../mutants-survivors.txt) gives a reason for each of the others.

## What is proved

Charon and Aeneas translate the crate to Lean, and [the tie](../../../lean/ties/VrfRefine/LatticeVrf/Statement/Calls.lean), a set of theorems about that translation, proves that, at category 1, the crate computes the [model of SPEC.md](../../../lean/Vrf/Lattice/Spec/Scheme.lean), which is the specification written in Lean with the hash as an oracle. Parsing, verification, key generation, evaluation and proving return on every byte string without panicking or overflowing, and their results are those of the model. The 128-bit fractions in which the prover computes the odds meet the precision set in section 7 of SPEC.md. The hash module is [SHAKE128 on the strings of section 2](../../../lean/ties/VrfRefine/LatticeVrf/Statement/Shake.lean). A [script](../../../lean/ties/test/lattice-vrf-run.sh) runs the vectors through the translation, except for the intermediate values of the first proof.

When a random oracle replaces SHAKE128, the bounds of Theorems 1 to 5 of [proofs.md](../proofs.md), which treat uniqueness, unbiasability, completeness, pseudorandomness and strong unforgeability in that order, hold for [games played with the code](../../../lean/ties/VrfRefine/LatticeVrf/Statement/Games.lean) on 64-bit targets. The bounds of Theorems 4 and 5 keep their module-LWE terms and assume that a prover reveals nothing beyond what section 7 of SPEC.md allows. They apply to one key, at most 2^64 requests for outputs or proofs, and no corruption. For n keys, the bound is a sum of n bounds of this form, each of which counts more work on the hash. After 2^64 requests, the bound on pseudorandomness is only about 2^-25 beside the module-LWE terms ([the design's README](../README.md#what-is-proved)). These bounds do not count the distance between SHAKE128 and a random oracle, which against quantum calls to an ideal permutation is bounded only by about 2^-4 after 2^64 proofs ([proofs.md](../proofs.md#6-pseudorandomness), end of section 6).

The proof leaves out src/cache.rs (the `LazyLock` that holds the shared matrices), src/traits.rs (printing), the derived `Debug` and `Hash`, cloning and erasure of keys, timing, the translators and the compiler. Every loop is bounded, because uniform draws stop after 2^21 bytes of a stream, as SPEC.md allows.

## Timings

The times below are means, in milliseconds, over the same 60 keys and inputs, on one core of a virtual 2.8 GHz Cascade Lake Xeon. Each is the lowest of five runs of the programs in turn, which [bench.sh](../../../code/bench.sh) makes and [bench.out](bench.out) holds. The host was shared with other guests, and the middle run of the five took up to 1.2 times as long. In both programs, proofs averaged 885.58 bytes.

| | Key generation | Parsing a key | Evaluating | Proving | Verifying |
|-|-|-|-|-|-|
| Rust, baseline x86-64 | 8.0 | 5.5 | 1.2 | 383 | 73 |
| C (vrf.c), AVX-512 | 7.1 | 4.9 | 0.91 | 107 | 21 |

Proving and verifying thus take about 3.5 times as long in the Rust as in the C. The times that the design quotes are for the C only, from [another run](../time.out). The table does not count the shared matrices, which a process expands once. Counting them, the first key took 26 ms. Verification is timed on a key that has already been parsed. The C expands eight responses together in hand-vectorised loops, whereas this crate expands them one at a time, as the specification does. Key generation in the Rust also prepares the key for use, a step that the C leaves to parsing. With `-C target-cpu=native`, proving and verifying took 1.3 times as long as in the Rust row.

## Limits

- **Constant time is tested on two builds but not proved.** The source follows section 7 of SPEC.md. It uses masks rather than branches on secrets, and it scans whole tables rather than indexing them with secrets. It multiplies secret numbers and divides only public ones. It relies on `std::hint::black_box` and on arithmetic shifts, which the compiler is free to turn into branches. The compiler turns some loops on secrets into vector multiplications, so key generation, evaluation and proving run under [`set_flags!`](../../../code/primitives/README.md). Builds with overflow checks add branches on secret data.
- **The test** is a [taint run](../../../code/taint/README.md), which marks the seed and the prover's randomness as secret and assumes that multiplications run in constant time. The checked programs differ from the release builds at three points, marking as public the public key, the claim and a state that has passed the guard, and the test program marks the output. Key generation, evaluation and proving run under Valgrind on two test vectors and two random keys. For the baseline x86-64 build and the AVX2 build, [the only reports](../../../results/taint-d-lattice.txt) were of the four branches that section 7 allows: the repeat of a uniform draw in key generation, and the verdicts of the walk, of the bounds on c and z, and of the guard. On the test vectors, each branch was reached the expected number of times. Seven controls, runs that must be reported if the check works, are reported in each build. Three plant an early exit in the walk and one branches on the output; each of the other three omits the mark that declares the public key, the claim or the final state public.
- **AVX-512.** Because Valgrind does not support these instructions, [steptaint](../../../code/taint/README.md#the-crates), which steps through machine code on the processor, runs a build for Cascade Lake on one test vector. It reports the same branches, and two loads in `value_cells` whose mask depends on the secret c, which the compiler made from a product. A processor may skip a masked load, so this build is not claimed to follow section 7. As a control, steptaint reports the vector products of each call in a build without `set_flags!`.
- The running time of `prove` depends on the claim, and therefore on the output. An output that must remain secret is computed with `evaluate` and is not compared with `==`, since `==` does not run in constant time.
- Long-lived secrets (`SecretKey`) are erased when they are dropped; stacks and temporaries are not.
- Faults and power analysis were not considered.
- The caller supplies the seed and the prover's randomness.
- Categories 3 and 5 run only in Python and in [the executable form of the Lean model](../../../lean/run/lattice-vectors.sh). The same is true of the variant whose bound on pseudorandomness grows by only 2^-128 per request beside the lattice terms (section 3 of the design's README).
- The crate was built only with rustc 1.99.1 on x86-64, and only clippy checked the minimum version in Cargo.toml.
