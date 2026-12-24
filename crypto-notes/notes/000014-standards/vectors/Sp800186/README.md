# Vectors for SP 800-186

| Files | Origin |
|---|---|
| `acvp/` | `internalProjection.json` for ECDSA-KeyGen and ECDSA-KeyVer from NIST's ACVP-Server, commit c719d09ba78c |
| `cavp/` | NIST's CAVP files for ECDSA keys, and points compressed by OpenSSL, from the Python package cryptography_vectors 50.0.2 |
| `wycheproof/` | Wycheproof, testvectors_v1, commit 3fa63dd0344a |
| `boringssl/` | BoringSSL, commit 32e349419193: multiples of the base points and square roots |
| `botan/` | Botan, commit a473354ff73b: square roots |
| `bouncycastle.vec` | G.2, computed by `outside/Koblitz.java` with Bouncy Castle 1.87 |
| `text.vec`, `orders.vec`, `matrices.vec` | The values in the standard, in FIPS 186-4 and in SEC 2, and cases for each condition of 2.1, 2.2, 3, B.1, C.1, E.3, G.2 and H |

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); BoringSSL (Apache-2.0).
