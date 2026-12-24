# The Ascon ring VRF in C, at 2^10 keys

The code here is a complete prover and verifier for [the Ascon ring VRF](../README.md) whose verifier reads the ring. It requires clang and AVX-512, and `taint` also requires Valgrind.

    python3 run.py time     # or test, taint, sanitize
    python3 crosscheck.py

Coins in the tests come from a fixed seed.

The times in time.out are *measured* single-core medians, given as prove / verify in ms. In the "Cached ring" column the ring has been parsed and hashed beforehand, and in the "Cold" column this is done every time. The "Estimate" column is the time that [calc.py](../calc.py) predicts from the loop measured by [bench.c](../bench.c) and [the shared cost model](../../../model/proofs.md). "AES" and "SHAKE" name the generator that expands the proof's seed tree and the challenge vectors. The "larger tree" row uses a larger seed tree, which shortens the proof and takes more time; run.py and crosscheck.py run it when given the argument `ascon-aes-13`. Some runs took twice as long when the machine was loaded.

| Variant | Bytes | Estimate | Cached ring | Cold |
|-|-|-|-|-|
| AES | 4,428 | 3.0 / 2.2 | **2.1 / 1.5** | 2.2 / 1.6 |
| The same, larger tree | 4,033 | 13 / 9 | 8.5 / 6.1 | 8.2 / 6.2 |
| SHAKE | 4,428 | 10 / 9 | 4.7 / 4.1 | 4.8 / 4.2 |

Proving times vary because of grinding: the prover hashes successive counters until one gives an admissible last challenge. Key generation runs in under 0.4 µs and evaluation runs in 0.7 µs (time.out). The code performs every step and precomputes only constants.

Of the design's [security theorems](../README.md#2-the-function), Theorem 1, for classical queries to random oracles, covers only the SHAKE row, and Theorem 2, for quantum queries, covers the 4,428 B proof on AES as well, with AES as an ideal cipher, for keys that prove under one generator alone. For the 4,428 B proof the theorems are stated on this code's hashes ([../proofs.md](../proofs.md#1-the-proof-system)). With the code's 16-byte salt, the bounds of Theorem 2 for anonymity and unforgeability lose a factor √Q for Q proofs, and on AES are stated up to 2^32 proofs.

**Tests** (tests.out). In the row shown in bold, the proofs of all 1,024 members verified, and every one-bit change to a proof or witness failed. Outsiders, false values, other statements and a [selector](../README.md#3-a-verifier-that-reads-the-ring) that sums three keys failed as well, where the selector is the committed bits that should pick one member's place in the ring. For the SHAKE row, a sample of these tests was run. crosscheck.py replaces the hash function of [ref.py](../ref.py), the Python reference implementation, by the hashing of this code. With that change, ref.py and this code accept each other's proofs in every row.

**Constant time.** The code is meant to have no branch or address that depends on the key, the member's index or the coins. For the two rows with the smaller seed tree, Valgrind found none on builds for AVX2, in which [our stand-ins](../../../code/taint/README.md) replace the AVX-512 instructions, and it reports both branches planted as controls, one on the output and one on the selector (taint.out). MemorySanitizer found none on instrumented builds for AVX-512, but it misses the planted branch on the selector, which the index reaches through carries. The timed binary itself was not checked, and the code does not erase the stack.

**Details beyond [the design](../README.md).**

- The proof system follows [../proofs.md](../proofs.md#1-the-proof-system) and [designs/d-symmetric/proofs.md](../../d-symmetric/proofs.md#protocol), and calc.py supplies its parameters.
- The order of leaves and constraints is determined by ref.py, as are the checks for zero padding, zero unused seed slots and a nonzero challenge. A proof has a fixed number of slots for the seeds that open the seed tree, and an opening may need fewer.
- The AES generators and the portable hash encoding are choices made in this prototype. Each node keys AES-128 on a salted counter in the manner of FAEST-EM, and the challenge vectors are expanded with AES-256. crosscheck.py specifies them.
