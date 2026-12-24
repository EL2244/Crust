# Vectors for the second text of SP 800-108

| Files | Origin |
|---|---|
| `text.vec` | Segments and bounds, written from the text |
| `acvp.vec` | Evenly spaced lines of NIST's KDF-1.0 and KDF-KMAC-Sp800-108r1 (ACVP-Server, commit c719d09ba78c) |
| `cavp.vec` | Evenly spaced lines of NIST's CAVP vectors for counter mode, as redistributed by the Python package cryptography_vectors 50.0.2 |

The complete files are read from the folder of the first text, without the cases for Triple DES. No outside source here gives the guards against key control, a counter that wraps, or an input that ends within a byte.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
