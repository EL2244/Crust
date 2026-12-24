# Vectors for RFC 9881

| Files | Origin |
|---|---|
| `text.vec`, `text/` | The examples, the objects of Appendix A, and the rules of section 5 on all values of the extension |
| `bouncycastle.vec`, `bouncycastle/` | Keys and deterministic signatures, computed by `../Pkix/outside/Keys.java` with Bouncy Castle 1.87 |
| `cryptography.vec` | The Python package cryptography_vectors 50.0.2 |
| `wycheproof.vec` | Lines of `../Fips204/wycheproof/` |
| `limits.vec` | Limits and refusals, written from the text |
| `../Pkix/hackathon/`, `../Pkix/pkits/`, `../Pkix/pkilint/`, `../Pkix/zlint/`, `../Pkix/boringssl/` | See [the README there](../Pkix/README.md) |

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); BoringSSL (Apache-2.0); pqc-certificates (IETF Trust, BCP 78); ZLint (Apache-2.0); pkilint (MIT).
