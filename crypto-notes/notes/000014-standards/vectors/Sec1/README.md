# Vectors for SEC 1

| Files | Origin |
|---|---|
| `acvp/` | `internalProjection.json` for ECDSA, KAS-ECC and the KDF of ANS X9.63 from NIST's ACVP-Server, commit c719d09ba78c |
| `cavp/` | NIST's CAVP files for ECDSA and that KDF, and signatures on secp256k1, from the Python package cryptography_vectors 50.0.2 |
| `wycheproof/` | Wycheproof, testvectors_v1, commit 3fa63dd0344a |
| `boringssl/` | BoringSSL, commit 32e349419193: encodings of points, and CAVP's vectors for cofactor Diffie-Hellman |
| `botan/` | Botan, commit a473354ff73b: key recovery |
| `openssl.vec`, `openssl-long.vec` | The output of `outside/openssl.py` with OpenSSL 3.0.13 |
| `bouncycastle.vec` | ECIES and MQV, computed by `outside/Schemes.java` with Bouncy Castle 1.87 |
| `parameters.vec` | The larger binary curves of SEC 2, by `outside/parameters.py` with OpenSSL 3.0.13 |
| `text.vec` | The values in SEC 1 and SEC 2, curves found with PARI 2.15.4 that fail one check each, encodings built from the module in C.8, and cases for each condition of 4.1.4, C.1, C.2 and `Requirements.lean` |

The standard has no vectors of its own. For point selection, further cases of key recovery and self-signing, and for the options of ECIES, `tools/random/Sec1.py` composes outside primitives as the text says.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); BoringSSL (Apache-2.0).
