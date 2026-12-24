# The alternating Ascon VRF in Rust

The crate documented here implements a post-quantum VRF whose key can be replaced verifiably. Its intended use is key transparency, in which a server publishes a *directory* of users' public keys and places each name at a *label*: the VRF value of that name. The server *rotates* in order to recover from a theft of its key. It moves every label to a new key and proves, with a single sumcheck called the *list proof*, that each new label matches its old one. Long lists are proved in pieces called *shards*.

The crate implements the [alternating Ascon VRF](../README.md#the-alternating-ascon-vrf) from sections 2 and 3 of [the design](../README.md). The period that one key serves is a *generation*. Labels come from E, a keyed form of the Ascon permutation, in even generations and from its inverse in odd ones, and a key is *even* or *odd* with its generation. The crate provides keys, labels, the proof of knowledge of a key, *direct proofs*, which show that one key fits the public key and some labels, and rotation with its list proof. Both key sizes are supported: the 128-bit keys in the tables of the design and the 136-bit keys for NIST category 1, the level of AES-128. With free memory, key search takes about 2^138 gates on the first and 2^141 to 2^142 on the second, against a nominal 2^143 (*estimated*, in the same section 3).

The code is ported from the design's prototypes in Python and C, referred to here as *the reference*. The prover for the sumcheck is taken from `prover.c`, which contains little else. The remainder comes from `ref.py`, `circuits.py` and those parts of [d-symmetric](../../d-symmetric/README.md) that they import.

The crate uses `std` and the note's crate [vrf-primitives](../../../code/primitives/README.md), which provides SHAKE, the rounds of Ascon and the portable product in F_2^128.

## Reading it

The zero-knowledge proofs use VOLE-in-the-head, in which the prover commits by growing trees of seeds (*seed trees*), with [*residue masks*](../../d-symmetric/README.md#residue-masks), FAEST v3's short commitment to the random field elements that hide the prover's constraint polynomial. A list proof adds one more such mask, a *pad*, for each message of the sumcheck, and sends the message with its pad added. A *lookup* answers a client's query for a name, and the design prices it at three labels.

| Path in `src/` | Contents |
|-|-|
| `lib.rs` | An example of a lookup and a rotation |
| `keys.rs`, `direct.rs`, `rotation.rs` | The scheme and its public API |
| `ascon/` | The permutation E, its Boolean circuit and its degree-9 constraints |
| `list/` | The sumcheck. `prover.rs`, `trace.rs` and `bitslice.rs` replace the C. |
| `vole/` | VOLE-in-the-head with residue masks and pads |
| `hash.rs` | One function for each use of the hash, with the text that it hashes |
| `arch/` | PCLMUL and AVX-512 wrappers with portable versions. All `unsafe` code is here. |

## Running it

    cargo test
    cargo run --release --example timings
    cargo test --release --lib time -- --ignored --nocapture   # times the bare sumcheck
    python3 ../ref.py time ascon 18                        # times the C
    cargo test --features portable                         # tests the portable code
    RUSTFLAGS="-C target-feature=+pclmulqdq" cargo test    # tests PCLMUL without AVX-512
    python3 tests/vectors/generate.py                      # rewrites the vectors

With `.cargo/config.toml`, the crate is built for the native CPU, just as the C is. Intrinsics are selected at compile time and left out by the feature `portable`.

The Rust code outputs the same bytes as the Python and C when given the same coins. The tests confirm this at both key sizes for public keys, labels, key proofs, proofs of three labels and rotations of 2^18 labels. Because the reference supports only 128-bit keys, the 136-bit vectors come from the reference as patched by [long_keys.py](../../../analysis/s-sys-transparency/long_keys.py). The tests further compare the bare sumcheck with the C on a random circuit, check F_2^128 against a known answer and the intrinsics against the portable code, rederive the constant tables of `vole/gadget/`, and reject tampered proofs, false statements and malformed input. They pass in all three builds: with AVX-512, with PCLMUL alone, and portable. [The record of mutants](../../../results/mutants-rotation.txt) counts the small source changes that the tests refuse, and [the list of survivors](../../../mutants-survivors.txt) gives a reason for each of the others.

## What is proved

The portable build is translated into Lean, and [the proofs](../../../lean/ties/VrfRefine/Rotatable/Statement/Joined.lean) show that, with SHAKE, it computes a [byte-level model](../../../lean/Vrf/Transparency/Statement/Bytes/Scheme.lean) of the scheme: keys, labels, the provers and, on all byte strings, the three verifiers (of a key's proof of knowledge, of direct proofs and of rotations), without panics or overflows. A *row* of a rotation pairs an old label with a new one, and is *true* if the new label is the one that `relabel` computes from the old under the two keys. On true rows, the prover for a rotation agrees with the model. On false rows it still returns a proof, and we claim nothing about what that proof hides. Which error a call returns is tested and not proved.

In [games played with this code](../../../lean/ties/VrfRefine/Rotatable/Statement/Games.lean), with SHAKE as a random oracle, honest proofs are accepted, accepted proofs yield keys, and [proofs hide the keys](../../../lean/ties/VrfRefine/Rotatable/Statement/Hiding.lean) up to a guess at them. If E binds its key, so that nobody finds two keys for one public key, then in the same games labels are unique, and no row of a rotation that the verifier accepts holds one of a name's two labels without the other. [Theorem 2](../../../lean/ties/VrfRefine/Rotatable/Statement/Privacy.lean) of `../proofs.md`, on privacy after a rotation, holds for a directory that runs this code, with E as a weak PRF and a separate table of random answers for each use of the hash. The audit in section 2 of that file, which also checks the lists against the directory's Merkle trees, is not played with the code. All these bounds are for classical attackers, and [TIES.md](../../../lean/TIES.md#ascon-rotation) gives their terms. Uniqueness and privacy are for a directory with one size of key, hiding and privacy need fresh coins and true rows, and labels that an intruder [plants](../README.md#attacks-tried) under a stolen key are outside the game of Theorem 2. The code uses index loops and few library calls, because the translator reads those. The intrinsics, erasure, the traits for comparing, hashing and printing, and failures to allocate memory are outside the translation.

## Timings

We report medians, measured on one core of a virtual 2.8 GHz Cascade Lake Xeon. Each figure is the least of the medians from five sequential runs of the programs. [bench.sh](../../../code/bench.sh) performs these runs, and [bench.out](bench.out) is their log. The host also ran other guests, and the middle of the five runs took up to 1.3 times as long. Keys have 128 bits in the first line of the table and 136 bits in the others. A shard is 2^18 labels long.

| Operation | Rust | C | The design's figure |
|-|-|-|-|
| Sumcheck, µs a label | 9.7 | 9.3 | 7.5, measured |
| Whole rotation proof, µs a label | 12 | | 8.0 with relabelling, partly estimated |
| Relabelling, µs a label | 0.16 from an odd key, 0.36 from an even key | | 0.2, estimated |
| Verifying a rotation, µs a label | 1.4 | | 0.33, partly estimated |
| Proving three labels, ms | 100 | | 3.5, estimated |
| Verifying three labels, ms | 92 | | 2.4, estimated |

The design took its figure of 7.5 µs from [another run](../time.out) of the same C. The times for a rotation omit building the circuit, which costs 36 ms and is done once for a given pair of keys. The portable sumcheck spends 92 µs on each label. The timing program uses up to about 370 MB of memory.

The times for the three labels of a lookup neither confirm nor refute the design's estimates. Those estimates assume that AES expands the proof's seed trees, and grow by about 7 ms if a hash does. To match the reference, this crate hashes decimal text with SHAKE256, and it makes those calls one at a time.

## Constant time

**Proving as a whole is not constant time.** The reference hashes the Python `repr` of its arguments, which turns secret seeds and *garbling labels* (secret strings behind the residue masks, unrelated to the directory's labels) into decimal strings of varying length. Switching `hash.rs` to a fixed-width encoding would remove that leak but change every vector.

The sumcheck prover, like the C, is written with no branch or address that depends on a secret. Key generation, labelling and relabelling are written the same way, with the key as the secret. Names get no such protection. Labelling escapes the bytes of a name in the way `repr` does, and branches on those bytes. A [taint run](../../../code/taint/README.md) marks two 136-bit keys as secret and releases only public keys, labels and the sumcheck messages. These steps and the one that writes a key and an intermediate Ascon state into a proof's witness trigger no report on a shard of 2^15 labels ([record](../../../results/taint-d-sys-transparency.txt)), and six planted leaks are caught. Valgrind inspects the machine code of the portable and PCLMUL builds; the other checker, steptaint, inspects that of a Cascade Lake build with AVX-512. Other parts of proving went unchecked, and no statistical test of timing was run.

Dropping a long-lived secret (`SecretKey`, `Rotator`) erases it. Stacks and temporaries are not erased. When a `Rotator` meets a shard longer than any before it, it frees its old working memory and leaves that memory unerased.

## Differences from the reference

Neither the Rust nor `ref.py` accepts a proof of the wrong length or a shard whose length is not a power of two. The design has no rule for a short last shard, and repeating that shard's last row would work.

- `prover.c` works inside a 1,100 MiB arena from `ref.py` and aborts when it is full, as it is at 2^20 rows. The Rust allocates what it needs, accepts 2^15 to 2^20 rows, and was run with up to 2^18.
- The Rust verifier divides by Δ, the last challenge of the VOLE-in-the-head proof, and so will not take Δ = 0. The hash that gives Δ takes a counter, which the prover steps through as a proof of work, and the prover skips any counter that yields Δ = 0.
- Like the C, the sumcheck prover gets the linear coefficient in a round over the rows (step 2 of [the sumcheck](../proofs.md#1-the-list-proof)) by solving the running claim for it. Solving it divides by a coordinate of the claim's point, which is why the Rust computes the coefficient directly where the coordinate is zero.
- Direct proofs are limited to 65,536 labels.
- The reference defines no byte encoding for keys, or for the labels sent with a proof. The encodings here are particular to this crate.

## Limits

This crate does not port these parts of the design: the [AES permutation](../README.md#the-aes-permutation), which labels short names with plain AES, the [anchored directory](../README.md#4-the-anchored-directory), which uses the VRF only for a name's first entry in a generation, the smaller [slim proof](../README.md#the-trade-off-for-lookups), and the directory's Merkle tree.

A label y is computed from u = H(directory, x), a hash of the encoded name x with an identifier of the directory. Like the reference, the crate hashes the literal word "directory" in place of such an identifier. Used as a plain VRF, the design outputs H(pk, x, y), which also covers the public key pk. The crate lacks this output, and so does the reference.

Callers must give each name, with its version and flags, an injective encoding, split long lists into shards, verify each key's proof of knowledge, and bind the public key and its size to the roots of their trees. A server must prove only lists that came out of `relabel`: `prove` itself does not check them. An auditor has to check that the key changes only at a rotation, that the two lists are the labels of the old tree and the new one, and that the new tree has the same leaves at the new labels. All randomness comes from the caller, through `CryptoRng`. The tests and the example take theirs from `/dev/urandom`.
