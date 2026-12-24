# eKEM in Rust

This crate implements eKEM as Section 7 of the paper specifies it, with SHAKE256, implicit rejection and coins derived from seeds. It has no dependencies. It needs x86-64 Linux, and at full size a processor with AVX-512 VNNI, since the portable routines are far too slow.

    sh tools/make.sh
    bin/ekem keygen secret > public
    bin/ekem encaps bob.key < public > ciphertext
    bin/ekem decaps alice.key secret < ciphertext

Both key files now hold the same 64 bytes, in hexadecimal. A key pair can be used for many ciphertexts.

| Call | Output | Seconds | Memory |
|-|-|-:|-:|
| `keygen` | a public key of 26,764,026 bytes and a secret key of 30,176,758 | 15 | 0.4 GB |
| `encaps` | a ciphertext of 10,248,940 bytes and the shared key | 17 | 0.4 GB |
| `decaps` | the shared key | 20 | 0.5 GB |

The times are processor times on one core of a 2.8 GHz Xeon. With the other cores busy they were up to half as long again.

A decapsulation whose running time depends on what it finds can give away the secret key. [CONSTANT-TIME.md](CONSTANT-TIME.md) explains how the code avoids this and how to test it after a change. It also lists the rare events on which the program stops although the specification would go on.

## Using it

The library has the functions `keygen`, `encaps` and `decaps`, which take `Params::ekem()`. A program that calls them must be built with the flags in `.cargo/config.toml`, which Cargo does not apply to a dependency, or it will get the portable routines. It should install `WipingAllocator`, call `forbid_dumps` and silence the panic hook, as `src/bin` does. Heap memory is then wiped when it is freed. The stack and the registers are not wiped, and nothing is locked against swapping.

- A rejected ciphertext of the right length gives an unrelated key, not an error.
- If `encaps` fails, do not retry with the same public key. Under a dishonest key, a failure can depend on the sender's secrets.
- Test a new key pair once before publishing it. Apart from health tests on the random choices there is no protection against faults, and nothing checks that the two parts of a secret key belong together.
- Randomness comes from `/dev/urandom`, which does not wait until it is seeded. In case it is weak, `keygen` and `encaps` take a *hedge* of 32 further bytes, on the command line as a last file name. If both repeat, so does the result.
- `keygen` never replaces a file. `encaps` and `decaps` delete an old key file if it has 0 or 129 bytes, the length of a shared key file, and refuse to replace any other.

## What the paper leaves open

**The secret key** consists of the public key, the 64 bytes z_rej, and one object that encodes the graph Δ = {(ya, y)} of the isometry a. Write an element ((x, z), (x', z')) of Δ as (X, Z) with X = (x, x') and Z = (z, -z'). For each i such that X_i is not a pivot, exchange X_i and Z_i. Then Δ has a basis (1 Σ) with Σ skew-symmetric. The G bits of the object indicate these i, and its symbols are Σ. Decapsulation returns an error if the secret key is not such an encoding, or if Expand aborts on its σ.

**The hedge** e enters the seed. KeyGen hashes [0, 1 ‖ ϱ ‖ e], and Encaps puts e in place of the 32 zero bytes in [6, 0^32 ‖ id]. The default e = 0 gives the algorithms of the paper.

**One more hash call** randomises an elimination in KeyGen, which reads 64h bytes of SHAKE256([10, s]) for its derived seed s. They affect only whether it aborts.

## Reading the source

| Files in `src` | Content |
|-|-|
| `kem` | the three algorithms on byte strings; the place to start |
| `steady` | their linear algebra |
| `matrix`, `field` | elimination, sorting networks, arithmetic modulo 37 |
| `params`, `wire`, `shake`, `error` | sizes, encodings, hash functions, errors |
| `sys` | all unsafe code: the allocator, system calls, and matrix products with and without AVX-512 |

Some names differ from the paper's. In particular, a *mask* in the code is a byte, 0 or 255, that selects a value without a branch.

| Code | Paper |
|-|-|
| `g`, `r`, `k`, `ka`, `al` | G, R, h + w, κ, ι |
| `text`; `body`, `gram` | the ciphertext; its first and second object |
| `tau` | the tag (not the functional τ) |
| `tags` | values of a functional (not the tag) |
| `ga`, `gm` | Δ, Γ₂ |
| `marks` | the indices i at which X_i and Z_i are exchanged |
| `cut`, `glue` | computing a subcode C(A), and joining two subcodes |
| `reads` | the equations from U₁, ..., U₄ |
| `pieces` | Tree |

## Tests

    cargo test --features testing    # small parameters
    cargo test                       # the release program refuses bad calls
    python3 tools/full.py            # full size, with the paper's test vector

The test vectors come from a second program, `tools/second.rs`. It uses the same formulas, but has its own elimination, sorting, multiplication and hashing, and compares the re-encryption byte by byte. `src/tests/vectors.txt` is its output on 172 small examples and 388 modified ciphertexts, in the format that `tools/vectors.sh` describes. Small parameters make rare events common, so these cover aborts, decapsulation failures, unusual pivots, and ciphertexts for which only one of the 15 systems gives the message.

The feature `testing` builds the program `ekem-test CALL p n w kappa FILES` for such parameters. It accepts p = 5, 13, 17, 29 or 37, even n, and κ ≤ min(w, 99) divisible by 3. There ι is the least square root of -1, and rejection sampling keeps the two-byte integers below the largest multiple of p³ that is at most 65536 and reduces them modulo p³. Unlike the release program, it reads these environment variables.

| Variable | Effect |
|-|-|
| `SEED` | ϱ is this number, as a little-endian integer |
| `BYTE` | replaces the byte 56 that names the parameter set (default 252) |
| `SLACK` | replaces the number 4096 in Expand |
| `OPEN` | fills σ in KeyGen, and the identifier that Encaps passes to Coins, with this byte |
| `LEAK=1` | adds a table look-up at a secret index, and prints which systems give a candidate |
