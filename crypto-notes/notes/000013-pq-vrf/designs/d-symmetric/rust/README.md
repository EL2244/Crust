# The Ascon VRF in Rust

This crate is a Rust implementation of the Ascon VRF from [the design](../README.md). The value at an input comes from one call to the Ascon permutation under a 136-bit secret, and a VOLE-in-the-head proof shows that the same secret fits the public key. The public key is *self-binding*: it commits even a dishonest owner to one secret, for any permutation (design, §3). The proof used is the design's *slim proof*, a shortened form of the FAEST proof, with its seed trees grown by AES (*AES trees*, §2). Files and identifiers name it lean (`src/lean`).

Public keys are 56 bytes long. Three parameter sets trade the length of a proof against time, with the same keys and outputs. Proofs are 3,464 bytes long at the *recommended* set, which is the default, longer at the *fast* set and shorter at the *slow* one. The crate relies on the standard library and on the [shared primitives](../../../code/primitives/README.md) of the note, which provide SHAKE, the portable AES and field product, and the Ascon permutation.

It is ported from `../lean.c`, and its keys, outputs and proofs are byte-identical to those of the C. Unlike the C, which takes inputs of exactly 32 bytes, it accepts inputs of any length. The API is laid out in `src/lib.rs`, together with a map from the modules to the design's sections, and the protocol fits on one page in `src/lean/prover.rs`.

## Running it

Run the commands below from this folder, so that `.cargo/config.toml` enables the processor's features. The backend is fixed at compile time: a build without AES-NI and PCLMULQDQ uses the slow portable one.

```sh
cargo test                       # vectors from lean.c, known answers and rejections
cargo test --features portable   # the same, with no intrinsics
cargo test --release -- --ignored   # flips every bit of a recommended and a fast proof
cargo run --release --example bench
cargo doc --document-private-items
```

The ten vectors cover all three parameter sets. They are made from the unmodified C by `tests/vectors/generate.py`. Given the argument 30, the script makes 300, and the crate matches those as well. The constant tables in `src/lean/crt/tables.rs` are generated. A test checks them against their definitions, and `WRITE_TABLES=1 cargo test tables` writes them. [The record of mutants](../../../results/mutants-ascon.txt) counts the small changes to the source that the tests reject; [the list of survivors](../../../mutants-survivors.txt) states a reason for every other one. The toolchain is Rust 1.99.1.

## What is proved

The crate, built with the portable backend, is translated to Lean.

- **The portable build computes the model.** The parsers, the verifier, key generation, evaluation and the prover are [proved](../../../lean/ties/VrfRefine/AsconVrf/Statement.lean) to return, for every input and at each of the three parameter sets, the values of [the design's model on bytes](../../../lean/Vrf/Symmetric/Statement/Bytes.lean). The module `src/oracle.rs`, which makes every call to a hash or a cipher, is [proved](../../../lean/ties/VrfRefine/AsconVrfHash/Statement.lean) to compute SHAKE and AES on the strings of bytes that the model gives to its hashes and ciphers.
- **Only the prover can panic.** The last challenge of a proof carries a [proof of work](../README.md#cheap-leaves-and-grinding), in which the prover tries successive counters and takes the first valid one. It panics when none of the 2^32 counters is valid. If the oracles are random, the ciphers are ideal and all proofs are made under one set, the probability of this is at most 2^-1044, even at an input of an attacker's choosing.
- **The design's bounds carry over.** Its bounds for uniqueness, correctness and pseudorandomness are [proved](../../../lean/ties/VrfRefine/AsconVrf/Statement/Games.lean) for games played with these calls, assuming random oracles and ideal ciphers. They [also hold](../../../lean/ties/VrfRefine/AsconVrfRaw/Statement.lean) if the attacker calls SHAKE on any string; uniqueness holds across the three sets, with the sum of the three bounds.
- **Many users.** Pseudorandomness is [proved](../../../lean/ties/VrfRefine/AsconVrf/Statement/Users.lean) against classical queries for many users, none of them corrupted, who prove under any of the sets, where each *request*, a call on an honest user for an output or a proof, counts as three proofs. The reduction is to an assumption on the Ascon permutation: that nobody who sees keys and values can list the first 128 bits of a key, or a value not yet shown (`../proofs.md`, section 9).

[A script](../../../lean/ties/test/ascon-vrf-run.sh) runs the vectors on the translation, by default with the prover on five of them. [TIES.md](../../../lean/TIES.md#ascon-vrf) lists what the proofs depend on. The x86 backend is not proved. It is tested against the portable one, both operation by operation and on the vectors.

## Timings

Proving times are means over 1,000 proofs, proofs of work included, and verifying times are medians. All were taken on one core of a virtual 2.5 GHz Cascade Lake Xeon. Each figure is the lowest of five runs, each of which ran the programs one after another. The runs are made by [bench.sh](../../../code/bench.sh) and their output is kept in [bench.out](bench.out). Other guests were sharing the host, and for the figures in the table the middle of the five runs took up to 1.2 times as long. Compared with the times that the design quotes from [a machine whose AES is faster](../../../model/timings.md), the C took 1.7 to 1.9 times as long. On this machine one trial of the proof of work lasts 5.3 ns, and on that one 2.7 ns.

| Parameters | Proof, B | Rust prove / verify, ms | C prove / verify, ms | Rust over C |
|-|-|-|-|-|
| Recommended | 3,464 | 7.5 / 3.4 | 6.2 / 2.6 | 1.2 / 1.3 |
| Fast | 4,103 | 1.8 / 0.72 | 0.88 / 0.39 | 2.0 / 1.8 |
| Slow | 3,204 | 48 / 23 | 44 / 18 | 1.1 / 1.3 |

Key generation in Rust takes 6.3 µs, and evaluation takes 1.1 µs. The C needs 6.2 and 1.8 µs, and its evaluation also builds the witness. The C code targets AVX-512, whereas the Rust uses 128-bit intrinsics and leaves everything else to the compiler. With the recommended parameters, the portable backend needs about 310 ms to prove and 120 ms to verify, measured over 100 proofs (360 and 130 ms in the middle run), and 190 µs to make a key.

## Constant time

The secret key is intended to affect branches and memory addresses only through what the verifier learns, namely the statement, the last hash of the transcript and the challenge. A [taint run](../../../code/taint/README.md) marks the secret and releases those public values. For every parameter set it [reports](../../../results/taint-d-symmetric.txt) nothing in key generation, evaluation or proving. It does flag five planted leaks, among them a build without `set_flags!`. Valgrind examines the portable backend and the AVX2 build of the other; steptaint examines an AVX-512 build for Cascade Lake and the fast set on AVX2. The default build targets the host processor and may differ from these.

Comparing two outputs takes variable time. The results apply to this compiler only, and no statistical test of timing was run. The portable field product is constant-time only where integer multiplication is. The build for AVX2 has vector multiplications in the prover, which therefore runs under [`set_flags!`](../../../code/primitives/README.md).

## Limits

- The crate shares [the design's limits](../README.md#summary). The Ascon *mode*, the way in which the design makes its keyed function from the permutation (§3), is new, and our attacks on it are in [a-cipher-modes](../../../analysis/a-cipher-modes.md). The AES trees are proved only for an ideal cipher. An attacker with c classical queries, and q quantum ones in D rounds, does *work* (√c + 2√(qD))². Uniqueness is also proved against quantum queries, with a bound that crosses 1/2 at work 2^121, and pseudorandomness against classical queries (`../proofs.md`, sections 6 and 8 to 11). For pseudorandomness against quantum queries there is only [a weak bound](../../../lean/Vrf/Symmetric/Written/Statement/Quantum.lean), which covers the model on bytes but not the translated code.
- The crate uses AES-256 in counter mode, as the C does, to expand a hash into the two random matrices that define the public key (M1 and M2 of the design's §3), the random weights with which the verifier's checks combine committed values and constraints, and the coins of the prover. `../lean.py` instead draws these directly from a random oracle. The expansion is covered in sections 9 to 11 of `../proofs.md`, which treat AES-256 as an ideal cipher.
- If two different proofs are given for the same input at the same set, the key is revealed (design, §1). For this reason the prover is deterministic. It is not protected against faults, and another program that holds the key must produce the same bytes.
- The crate does not interoperate with `../lean.py`, which expands its seed trees with a hash and uses other encodings. The 128-bit form in `lean.c` has not been ported.
- The 33 random bytes of a key come from the caller. Long-lived secrets (`SecretKey`) are erased on drop, but stacks and temporaries are not.
- All of the crate's own unsafe code is in `src/primitives/backend/x86.rs`, and x86-64 is the only architecture that has been tested.
