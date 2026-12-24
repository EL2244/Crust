# Vectors for the second text of SP 800-185

| Files | Origin |
|---|---|
| `text.vec` | The examples in the text, and the ends of each domain |
| `examples.vec` | NIST's examples for KMAC and TupleHash, as in the tests of PyCryptodome 4.6.0, and the first of those for TupleHashXOF and ParallelHashXOF |
| `acvp.vec`, `acvp-monte.vec` | NIST's ACVP vectors (ACVP-Server, commit c719d09ba78c), by `tools/convert/Sp800185Second.py`: every fifth short case and the Monte Carlo tests |
| `wycheproof.vec` | Every third of Wycheproof's vectors for KMAC (commit 3fa63dd0344a) |
| `pycryptodome.vec` | `tools/random/Sp800185Second.py 185 8` with OpenSSL 3.0.13 and PyCryptodome 4.6.0 |

The complete files of ACVP, Wycheproof, Botan, OpenSSL and Rooterberg are read from the vectors of the first text. ACVP's cases with a KMAC key that ends within a byte (1391 of 1600), or with a last block of ParallelHash shorter than a byte, are left out.

No outside case run here has a key, name, customization string or member of a tuple that is not whole bytes, or a last block of ParallelHash shorter than a byte.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); NIST's examples (NIST); PyCryptodome (BSD-2-Clause AND Unlicense AND MIT).
