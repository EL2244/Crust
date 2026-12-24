# Vectors for RFC 8452

| Files | Origin |
|---|---|
| `text.vec`, `appendixC.vec` | Sections 7 and 8 and Appendices A and C with their intermediate values, and the constants in the text |
| `acvp/` | NIST's ACVP vectors for AES-GCM-SIV, from ACVP-Server at commit c719d09ba78c |
| `boringssl/` | BoringSSL's vectors, most of them made by the reference code of the authors, from `crypto/cipher/test` at commit 32e349419193 |
| `botan/` | Botan's vectors, with messages of up to 1 KiB, from `src/tests/data` at commit a473354ff73b |
| `openssl/` | OpenSSL's vectors for AES-GCM-SIV, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `rooterberg/` | Rooterberg's vectors for AES-GCM-SIV, at commit d446fbab802c, not sampled here |
| `wycheproof/` | Wycheproof's vectors for AES-GCM-SIV, at commit 3fa63dd0344a |

No vector reaches the limits of 2^36 bytes, which theorems state (`encrypt_eq`, `decrypt_eq_some`).

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); BoringSSL (Apache-2.0).
