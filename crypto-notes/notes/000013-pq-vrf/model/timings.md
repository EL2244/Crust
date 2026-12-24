# Unit costs on our test machine

These are the costs of basic operations on a single machine. We use them to estimate a design's running time from a count of its operations, and to compare it with published timings.

Times are for a single core and *measured*, except where marked otherwise. The machine is a virtual Intel Xeon that reports itself as Cascade Lake. Its clock is 3.3 GHz in scalar code and 2.7 GHz under AVX-512 multiplication, and it lacks SHA-NI, VAES, GFNI and IFMA. Scripts load the same figures, in nanoseconds, with `T = json.load(open("model/timings.json"))["ns"]`, and the field `detail` explains what each key means. References are by ePrint number.

## How to estimate a running time

1. **Count the operations, sum their unit costs, and multiply the result by 2.** The unit costs are those of tight loops in cache, and the factor allows for additions, packing, copying and cache misses. The three checks under [Evidence for the rules](#evidence-for-the-rules) found it between 1.5 and 2.6. Times found this way carry the mark *estimated*.
2. **Convert published cycles at 0.35 ms per million for Skylake-family processors** (including Kaby, Coffee, Comet and Cascade Lake), 0.28 for Haswell, and **0.5 for Ice Lake or later, Zen 3 or later, and Apple M**. Multiply published milliseconds by the paper's clock to get cycles, and take the turbo clock as that clock unless the paper says turbo was off. Leave out the factor of 2 for these.
3. Reserve multi-lane and pipelined figures for cases with that many independent operations ready simultaneously. A Merkle path, one hash chain or one long transcript uses the single-lane figure.
4. Cost both sides of a comparison with the same primitives. Just the choice of hash and lane count changes a time by a factor of 17. Count two estimates within a factor of 2 of each other as a tie.

## Yardsticks

| Scheme | Key generation | Sign or prove | Verify |
|---|---|---|---|
| Ed25519, OpenSSL 3.0 |  | 42.6 µs | 114 µs |
| ECVRF on edwards25519, tuned (*estimated*; our yardstick for ECVRF) | 18 µs | 100 µs | 100 µs |
| ECVRF from OpenSSL's routines (*estimated*) |  | 120 µs | 240 µs |
| ML-DSA-44, OpenSSL 4.0 | 126 µs | 676 µs | 136 µs |
| Dilithium2, AVX2 (*quoted*, 2023/1683 Table 2, converted; our yardstick for ML-DSA-44) | 40 µs | 110 µs | 40 µs |
| SPHINCS+-SHA2-128s, AVX2 (*quoted*, 2023/1683 Table 2, converted) | 20 ms | 150 ms | 260 µs |

The Ed25519 and ECVRF rows are for edwards25519, and are not timings of [the P-521 combiner](../designs/d-hybrid/README.md).

A single X25519 multiplication X runs in 36.6 µs. The tuned ECVRF row is 0.5 X for a key, 2.5 X + 2 E to prove and 2.4 X + 4 E to verify, where E = 4 µs is a field exponentiation (converted from the inversion in 2017/264, Table 3). It counts a base-point multiplication as 0.5 X and a double multiplication as 1.2 X. The OpenSSL row is 2 X + one Ed25519 signature + 2 E to prove, and two Ed25519 verifications + 2 E to verify. The measured ML-DSA row was taken with the OpenSSL bundled inside Python's `cryptography` package. The Dilithium2 and SPHINCS+ rows are Ice Lake counts, so they are converted at the estimated rate of 0.5.

## Hashing one short block

Each figure is the cost of one call on 64 bytes, amortised over the lanes.

| Function | One lane | AVX2 (4 Keccak lanes, else 8) | AVX-512 (8 Keccak lanes, else 16) |
|---|---|---|---|
| SHAKE128 (one permutation, 168-byte rate) | 314 ns | 121 ns | 53.4 ns |
| SHAKE256 (one permutation, 136-byte rate) | 313 ns | 121 ns | 53.3 ns |
| SHA-256 compression | 171 ns | 45.1 ns | 18.1 ns |

The lanes are held transposed; gathering 64 bytes in and scattering 32 out adds 10.3 ns per hash. Padded SHA-256 needs a second compression for inputs longer than 55 bytes. Four Keccak lanes under AVX-512VL cost 63.5 ns apiece. OpenSSL hashes one long stream at 2.1 ns per byte in SHAKE128, 2.57 ns in SHAKE256 and 2.48 ns in SHA-256, and a single short hash through its ordinary interface costs 485 ns (SHAKE256) or 605 ns (SHA-256).

## AES and GGM trees

| Operation | AES-128 | AES-256 |
|---|---|---|
| One block under a fixed key, eight in flight | 1.56 ns | 2.12 ns |
| One block in a dependent chain | 9.94 ns | 13.6 ns |
| One key schedule in a dependent chain | 26.1 ns | 35.5 ns |
| Fresh key and one block, many keys | 8.88 ns |  |
| Fresh key and twice its length in output, many keys | 9.99 ns | 26.4 ns |

Like an Ice Lake, this machine completes 2 AES rounds per cycle. A Skylake completes one (2023/1683, Section 6.1, whose limit of 0.625 cycles a byte amounts to ten cycles for the ten rounds of a block), so fixed-key AES costs half as much here as the Skylake rate implies.

The next table prices the seed trees of [VOLE-in-the-head](../../000006-faest/README.md#how-faest-signs). In a half-tree (2022/1431, and 2024/097 for these proofs), a single hash call produces both children of a node: one is the hash of the parent, and the other its XOR with the parent. In the last two rows AES in counter mode, keyed by a leaf's seed, also produces a long string, the leaf's *tape*. The tapes are then *folded*, that is, added by XOR into the VOLE vectors: the sum of all tapes and, for each bit of the leaf's index, the sum of the tapes whose index has that bit set.

| Cost per leaf, 4,096 leaves of 128 bits, inner nodes included | Time |
|---|---|
| Correlated half-tree from fixed-key AES, seeds only | 1.95 ns |
| GGM tree with AES rekeyed at each node, seeds only | 9.95 ns |
| GGM tree with eight-lane SHAKE, seeds only | 52.9 ns |
| Rekeyed AES tree, two AES blocks as each leaf's commitment, all absorbed by eight-lane SHAKE128 | 31.5 ns |
| Tree, leaf commitments and absorption all in eight-lane SHAKE128 | 116 ns |
| VOLE-in-the-head leaf: the committed AES leaf, and a 2,048-bit tape expanded and folded | 71.2 ns |
| VOLE-in-the-head leaf with a 16,384-bit tape | 302 ns |

It follows that a VOLE-in-the-head leaf costs about 38 ns, plus 2.1 ns per 128 bits of tape. Absorbing a leaf's 32-byte commitment in a single lane of SHAKE128 costs another 50 ns. These rows do not tell us which leaf commitment binds a malicious key owner. That argument must come from the design.

## Binary fields

| Multiplication | Independent | In a dependent chain | Inner product, per term |
|---|---|---|---|
| GF(2^128) | 1.82 ns | 6.4 ns | 1.21 ns |

## Lattice arithmetic

These figures serve the checks of the factor of 2 below.

| One polynomial of degree 256 | 32-bit words (q < 2^30) |
|---|---|
| NTT, AVX-512 | 176 ns |
| Inverse NTT, AVX-512 | 227 ns |
| Pointwise multiply and add, AVX-512 | 40.4 ns |
| NTT, scalar | 1.28 µs |
| Pointwise product, scalar | 366 ns |

## Memory

Reading main memory costs 0.083 ns per byte, and a dependent random access within 256 MB takes 159 ns.

## Evidence for the rules

The Skylake rate relates published Skylake cycle counts to timings, on this machine, of different implementations of the same algorithms.

| Algorithm (ePrint source) | Cycles, quoted | Here | ms per million cycles |
|---|---|---|---|
| SHA-256, per byte (2016/770, Table 2) | 6.91 | 2.48 ns | 0.36 |
| SHAKE128, per byte (same table) | 5.56 | 2.1 ns | 0.38 |
| Four-lane AVX2 Keccak, per block (same table, ParallelHash128 × 168) | 388 | 121 ns | 0.31 |
| X25519 (2017/264, Table 4) | 107,831 | 36.6 µs | 0.34 |

The other two rates are *estimated*. Skylake spends 0.75 to 0.85 of Haswell's cycles on the four algorithms above (0.78 for X25519, from the same Table 4), so we take the Haswell rate as 0.8 times the Skylake rate. MAYO-1 runs in 1.3 to 2.0 times as many cycles on Skylake as on Ice Lake (2023/1683, Table 1), and extending that one ratio to all later processors is a guess that is good to perhaps 40%. The upper end of that range belongs to the expansion of its keys by AES, where this machine performs like Ice Lake. The ratio is 1.2 to 1.3 with keys already expanded, and a rate of about 0.44 would follow from it. Published code that makes heavy use of SHA-NI, GFNI, IFMA or wide carry-less multiplication may run 2 to 4 times slower still on this machine, and for such code counting operations is the safer course.

| Check of the factor of 2 | Sum of units | Whole implementation | Ratio |
|---|---|---|---|
| ML-DSA-44 verification, scalar: 89 Keccak, 13 NTTs, 20 products | 52 µs | 136 µs (measured) | 2.6 |
| The same in AVX2, with the key hashed: 80 Keccak in four lanes and 19 in one, AVX-512 NTTs and products | 19 µs | 40 µs (2023/1683, converted) | 2.1 |
| SPHINCS+-SHA2-128s signing: 2.22 million compressions, eight lanes at a time | 100 ms | 150 ms (2023/1683, converted) | 1.5 |

Two of these three checks rest on the cycle conversion, at the Ice Lake rate. None of the checks covers a whole proof system, and provers that use a lot of memory may well exceed this factor.

## Method

The sources are kept in bench/. `build.sh` builds them, `run.sh` performs one pass, `report.py` produces this page and timings.json from the passes kept in bench/raw, and `compare.py` checks that a new pass stays within a factor of ten of the stored ones. A figure is the lowest median over at least 4 passes, from whichever of gcc 13 and clang 18 gave the faster build, and thus describes a quiet machine. The slowest pass took 1.02 times as long as the figure on the median row, and 1.6 times as long on the worst row, even on cores reserved for timing. Hence a prototype's timing is comparable only if it, too, is the lowest median of repeated runs. gcc's builds of the AVX-512 hashes were up to 1.5 times faster than clang's.

Before timing, the code cross-checks AES, SHA-256 and SHAKE with OpenSSL, and the field and the NTTs with plain reference code. The AVX2 and four-lane hashes use the same source code at another width. No separate test covers the tree or inner-product loops. The commands are in [runs.toml](runs.toml), and running `python3 run.py model` in the note's folder repeats them.
