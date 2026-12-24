# Vectors for SP 800-38C

| Files | Origin |
|---|---|
| `cavp/` | NIST's CAVP vectors for CCM, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c: CCM, and CCM with the inputs of ECMA-368 |
| `wycheproof/` | Wycheproof's vectors for AES-CCM, at commit 3fa63dd0344a |
| `text.vec`, `example4.txt` | The examples, with their intermediate values, and the limits in the standard |
| `long.txt` | Inputs at the limits of A.1 and A.2.2, by `long.py` with the Python packages cryptography 51.0.1 and PyCryptodome 4.6.0 |

No source gives associated data of 2^32 octets or more, and its encoding is tested alone.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
