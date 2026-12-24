# Vectors for RFC 8439

| Files | Origin |
|---|---|
| `text.vec` | The examples, states, parameters and test vectors of the text |
| `limits.vec` | The limits on lengths, the blocks, the padding and the sources of nonces, written from the text |
| `wycheproof/` | Wycheproof's vectors for ChaCha20-Poly1305, at commit 3fa63dd0344a, and for ChaCha20 at the end of the block counter, at commit a3d5d1423f25, without the cases for XChaCha20 |
| `pyca/` | BoringSSL's and OpenSSL's vectors, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `boringssl/` | `crypto/poly1305/poly1305_tests.txt` of BoringSSL, commit 32e349419193: long inputs and chains of carries |

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); BoringSSL (Apache-2.0).
