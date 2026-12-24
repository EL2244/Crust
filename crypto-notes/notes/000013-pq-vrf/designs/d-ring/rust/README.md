# The Ascon ring VRF in Rust

A ring VRF proves that an output belongs to one of a list of public keys, the *ring*, without revealing which. For rings of 1,024 keys, this crate implements the ring VRF of sections 2 and 3 of [the design](../README.md), which is built from the Ascon permutation and a VOLE-in-the-head proof. A public key is 40 B and a proof is 4,428 B. Run with the same coins, it produces proofs identical to those of [the C prototype](../c/README.md). Its *portable build*, which uses no intrinsics, is [proved in Lean](#what-is-proved) to compute the design's *model*, that is, the scheme [as written in Lean](../../../lean/Vrf/Ring/Statement/Code.lean), on bytes and at the code's parameters. Its only dependency is [vrf-primitives](../../../code/primitives/README.md), which supplies Ascon, SHAKE128, AES, field products and erasure.

There are two suites, with the same keys, outputs and sizes. They differ in how they expand the *seed tree*, the tree of seeds inside each proof, and the *challenge vectors*, the random weights of the verifier's checks. `Suite::Aes` expands them with AES, and `Suite::Shake` with SHAKE128. The theorems treat SHAKE128 as a random oracle, and for the first suite AES as an ideal cipher. They hold for keys that are used in one suite alone, which the crate does not enforce. Against classical queries, the bounds on pseudorandomness, anonymity, forgery and framing (making a proof that carries an honest member's output) are weaker with AES.

## Reading it

`src/lib.rs` begins with an example of the API. `function.rs` implements the design's [keyed function F](../README.md#2-the-function), which gives both the public key and the value that is hashed to the output. `ring.rs` has the [*selector*](../README.md#3-a-verifier-that-reads-the-ring), the committed bits that pick the prover's place in the ring, and the *table polynomial*, whose value at the selector is the public key at that place. The witness and the constraints are in `circuit.rs`. All the hashes and generators are in `oracle.rs`. `voleith/mod.rs` holds the prover and the verifier side by side, and the same folder contains the seed tree and the [*residue masks*](../../d-symmetric/README.md#residue-masks), FAEST v3's short commitment to the random field elements that hide the prover's constraint polynomial. The tables for the masks are constants, and a test derives them again. The only unsafe code in the crate's own source is seven calls in `backend/x86.rs`, each made once the CPU features it needs have been detected.

## Running it

    cargo test                                  # known answers, the C's vectors and rejections
    cargo test --release -- --include-ignored   # adds the exhaustive tests, in about seven minutes
    cargo test --release --features portable    # uses no intrinsics
    cargo run --release --example timing

The default tests compare eight complete proofs with those of the C, check AES and the field against published answers, and compare the x86-64 backend with the portable one. They reject altered and malformed proofs, other statements and false witnesses. Ascon and SHAKE128 are tested within vrf-primitives. In each suite, the exhaustive tests verify a proof made by every member, and compare the XOR of those proofs with the C's. They further reject all 35,424 one-bit changes to a proof in each suite, and all 1,195 one-bit changes to a witness. [The record of mutants](../../../results/mutants-ring.txt) counts the small changes to the source that the tests refuse; [the list of survivors](../../../mutants-survivors.txt) gives a reason for each of the others. The vectors can be regenerated from the unmodified C with `tools/make_vectors.py`.

## Timings

The figures are medians over 101 proofs, in ms to prove and to verify with a ring that has been parsed and hashed beforehand, on one core of a virtual 2.8 GHz Cascade Lake Xeon. Each is the smallest of five runs of the programs in turn, which [bench.sh](../../../code/bench.sh) makes and [bench.out](bench.out) holds. The host was shared with other guests, and for the entries in the table the middle run took up to 1.2 times as long, and the slowest up to 2.5 times. The C took between 1.1 and 1.6 times as long as the 2.1 / 1.5 ms and 4.7 / 4.1 ms that the design quotes from [a machine with faster AES](../../../model/timings.md).

| Suite | Rust | C | Rust over C | Rust, portable backend |
|-|-|-|-|-|
| AES | 6.0 / 4.2 | 3.1 / 2.4 | 1.9 / 1.8 | 170 / 160 |
| SHAKE | 9.4 / 7.3 | 5.4 / 4.6 | 1.7 / 1.6 | 45 / 27 |

The C uses AVX-512 throughout, whereas the Rust calls on special instructions only for AES, Keccak and field products. An evaluation in Rust runs in 1.2 µs, compared with 0.90 µs for the C, and a ring loads in 0.2 ms. On processors other than x86-64, the portable backend is used.

## What is proved

The function F is a new *mode* of Ascon, a way of making a keyed function from the permutation, and [section 2 of the design](../README.md#2-the-function) names the properties that its theorems need of it. An attacker with c classical queries, and q quantum ones in D rounds, does *work* (√c + 2√(qD))². A forgery *of a statement* is an accepted proof for a ring of honest keys, an input and a message on which no member has proved, so a second proof of a statement already proved does not count.

The portable build is translated to Lean, and [proved](../../../lean/ties/VrfRefine/AsconRing/Main.lean) to compute the design's model in both suites with no panic: the verifier on every byte string, the parsers, ring loading, evaluation, the prover and the hash module.

With random oracles at its hash calls, ideal ciphers for AES, every key used in one suite alone and no honest member corrupted, it meets the model's bounds in [the shared games](../../../lean/GUIDE.md#the-shared-games), against classical and quantum queries. The advantages against our mode of Ascon stay as terms in these bounds, and forgery is of statements, not of proofs. With the crate's 16 bytes of salt, the quantum bounds on honest members lose a factor √n for n proofs. They say nothing from 2^64 proofs on, or once n times the attacker's work reaches 2^126. For pseudorandomness and left-or-right anonymity the limits are 2^63.5 and 2^124. In the AES suite these quantum bounds are also the only ones for classical attackers.

The x86-64 backend, which the default build uses where the processor allows, is tested and not proved. Erasure, formatting and most derived traits are not translated. [TIES.md](../../../lean/TIES.md#ascon-ring-vrf) lists what the proofs rest on.

## Constant time

No branch or address is supposed to depend on the key, the member's index or the coins. Two things are exempt: whether the key is in the ring, and the public challenge. Builds for AVX2 and AVX-512 have vector multiplications in reading a key and in the prover, which therefore run under [`set_flags!`](../../../code/primitives/README.md).

A [taint run](../../../code/taint/README.md) marks the key and the coins as secret, releases the hashes that give the challenge, and runs evaluation and proving in both suites. Valgrind runs both backends, without AVX-512, and steptaint runs the default build with it, and builds for AVX2 and for Cascade Lake. The two tools [reported](../../../results/taint-d-ring.txt) only the membership test and six planted leaks, of which one was a build without `set_flags!`.

Erasure covers long-lived secrets (`SecretKey`) once they are dropped, along with the witness and the prover's secret heap buffers; stacks and other temporaries are not erased. Erasure, and the words of all ones or all zeros that stand in for branches on secret bits, both rely on `std::hint::black_box`, which works only on a best-effort basis.

## Limits

- This crate does not port the C's variant with a larger seed tree (4,033 B).
- Rings have exactly 1,024 keys, and a smaller group fills the spare places by repeating a member. The prover is then hidden only among the distinct keys.
- According to section 1 of the design, each deployment puts its own label in the hashes. Neither the C nor [ref.py](../ref.py), the Python program that specifies the protocol, has such a label, and so this crate has none either. Without it, all the crate's users count towards one shared limit of 2^30 keys, beyond which the design needs longer keys.
- The 20 random bytes of a key, and the 60 bytes of coins for each proof, come from the caller. Knowing a proof and its coins is enough to recover the key.
- The last challenge carries a proof of work: the prover hashes successive counters until one yields an admissible challenge. It tries at most 2^32 counters, returning `Error::NoChallenge` if none of them yields a challenge. Roughly one counter in 5,000 yields a challenge.
- The crate is built and tested only on x86-64, with stable Rust 1.99.1.
