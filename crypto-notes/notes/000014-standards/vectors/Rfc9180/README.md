# Vectors for RFC 9180

| Files | Origin |
|---|---|
| `appendix-short.json`, `appendix-long.json` | Appendix A, in the form of the file below |
| `erratum-7121.vec` | The clamped keys for X25519 of [erratum 7121](https://www.rfc-editor.org/errata/eid7121) |
| `cfrg/test-vectors.json` | The file that Appendix A cites, from the Python package cryptography_vectors 50.0.2 |
| `text.vec` | The tables in the RFC, both sides of the check on private keys for X25519 and X448, and of each condition that the text puts on inputs |
| `limits.vec` | Inputs at the limits of a small KDF, counted from the labels in the RFC |
| `go.vec` | The output of `outside/hpke.go` with Go 1.27.5. Its first lines take an input, found by search, on which the first candidate for P-256 is rejected |
| `wycheproof/` | Wycheproof's files for X25519 in the base mode, at commit c0cfeee06548. BoringSSL has the same files |
| `botan/hpke.vec` | `src/tests/data/pubkey/hpke.vec` of Botan at commit a473354ff73b, the sets for P-384, which were computed with OpenSSL 3.6.4 |
| `boringssl/` | BoringSSL, commit 32e349419193: from `crypto/hpke/` the edge cases of draft-ietf-hpke-hpke-06, Appendix D, and sets for P-384, and from `crypto/evp/test/` encapsulated keys that are refused |

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); Botan (BSD-2-Clause); BoringSSL (Apache-2.0); CFRG's test-vectors.json (IETF Trust, BCP 78); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
