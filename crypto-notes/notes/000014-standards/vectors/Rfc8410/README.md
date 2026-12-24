# Vectors for RFC 8410

| Files | Origin |
|---|---|
| `text.vec` | The examples, the objects of section 9, and the rules of section 5 on all values of the extension |
| `bouncycastle.vec` | Keys and deterministic signatures, computed by `../Pkix/outside/Keys.java` with Bouncy Castle 1.87 |
| `cryptography.vec` | The Python package cryptography_vectors 50.0.2 |
| `wycheproof/` | Wycheproof, testvectors_v1, commit 3fa63dd0344a |
| `limits.vec` | Limits and refusals, written from the text |
| `../Pkix/pkilint/`, `../Pkix/boringssl/` | See [the README there](../Pkix/README.md) |

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); BoringSSL (Apache-2.0); pkilint (MIT).
