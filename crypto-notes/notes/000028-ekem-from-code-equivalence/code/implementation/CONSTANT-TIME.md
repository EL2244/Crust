# Constant time

An attacker who learns whether decapsulation found a candidate for the message can recover the secret key with on the order of ten thousand chosen ciphertexts (Section 5.4 of the paper). Ordinary Gaussian elimination takes a time that depends on the rank, so it will not do.

The code is written so that branches, memory addresses and allocations depend only on the public key and the ciphertext, apart from the rare events listed below. This property is tested, not proved. The notation is that of Section 7, and a *mask* is here a byte, 0 or 255, that selects a value without a branch.

## The method

Arithmetic modulo 37 uses multiplications and minima, with no table or division on secret values. Matrix products do not skip zeros. A secret order is computed by a sorting network, and applied to the rows of a matrix by repeating its swaps under masks.

There are two kinds of elimination.

- `clear` is for matrices that should have full rank. It adds each of the next 80 rows to the pivot row, under a mask that is set while the pivot is zero, and branches only on whether it is still zero. If so, either the missing pivot shows in the public key or ciphertext anyway, or the call aborts.
- `exact` is for matrices whose rank is secret. Rows never move. It finds the pivot of a row by a masked scan, and selects the entries in pivot columns by a product with unit vectors.

**Key generation** applies the signed permutation with the sorting network. This can make a column sparse, so random combinations of later rows are added to 64 rows before the elimination. The bit list of the secret key is computed by `exact`, on the last 69 coordinates only.

**Encapsulation** sorts the h pairs of consecutive positions by whether they lie inside or outside the secret half, so that the equations for each subcode have a fixed shape. It solves them and joins the subcodes on the first block.

**Decapsulation** rejects an invalid encoding at once, since anyone can recognise one. Otherwise it computes the four spaces and solves all 15 systems with `exact`, computes 15 tags, and selects the message by masks. It then encrypts this message again, or the message 0 if no candidate has the right tag. Encoding the result would take branches, so it compares spaces and functionals with those of the ciphertext by a matrix product and a rank computation. Encodings are unique, so this is the same as comparing bytes.

## Where the program departs from the specification

Fixed shapes and bounded searches can fail. The probabilities are estimates, for honestly generated keys.

| Event | Effect | Probability |
|-|-|-|
| The next 80 rows supply no pivot in KeyGen or Enc | `keygen` or `encaps` fails; `decaps` rejects | below 2^-400 |
| The same happens when `decaps` inverts a | `decaps` fails on every ciphertext under this key | about 2^-410 |
| Fewer than 1098 pairs of positions lie inside J or inside I | `encaps` fails; `decaps` rejects | below 2^-428 |
| The 64 random combinations do not suffice | `keygen` fails | below 2^-320 |
| A bit before the last 69 in the bit list of the secret key would be 1 | `keygen` fails | below 2^-350 |
| A health test fails | `keygen` or `encaps` fails | below 2^-290 |

The health tests catch a faulty build that does not draw the permutation, the signs, z_rej, the halves or the message.

Decapsulation thus has two branches on secret data. Before it processes the ciphertext, it checks the encoding of the secret key and inverts a, which depends on the key alone. And it rejects early if the re-encryption aborts or meets the first or third event, which depends only on the public key and the halves derived from the selected message.

## The test

    sh tools/make.sh
    python3 tools/watch.py
    python3 tools/trace.py 37 64 9 6
    python3 tools/trace.py 5 50 8 3
    python3 tools/trace.py              # full size

`watch.py` rebuilds the programs from their assembly code, standard library included, with added instructions that keep a 32-bit checksum. It covers every basic block entered, every address formed from registers, the operands of divisions, and the arguments of calls to copy, compare, allocate, read and write. `trace.py` then checks that calls with different secrets have the same checksum, as long as the public bit lists in their encodings are the same.

The checksums are equal on both small sets, with 24 key generations, 24 encapsulations and 90 decapsulations each, and they differ once a table look-up at a secret index is added as a control. At full size they are equal for the script's two key generations, two encapsulations and six decapsulations. At every size the decapsulations include a ciphertext that is accepted, and ones that are rejected for having no candidate, for a wrong tag and for a wrong re-encryption.

The test does not see inside the C library, and says nothing of instructions or caches whose time depends on the data, of power consumption or of faults. It applies to one build: ours used rustc 1.99.0-nightly, the AVX-512 routines and the flags in `.cargo/config.toml`. The compiler warns that it does not know three of these flags, and passes them on to LLVM. Cargo ignores all of them if `RUSTFLAGS` is set or the crate is built as a dependency.
