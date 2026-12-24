# Vectors for SP 800-38D

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP vectors for GCM, GMAC and XPN, from ACVP-Server at commit c719d09ba78c |
| `cavp/` | NIST's CAVP vectors for GCM, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `wycheproof/` | Wycheproof's vectors for AES-GCM and AES-GMAC, at commit 3fa63dd0344a |
| `text.vec` | The examples, limits and tables in the standard, and the fields of IVs |
| `wrap.vec` | The Wycheproof vectors in which the counter wraps, repeated for the short runs |
| `rfc8452.vec` | The examples of GHASH in Appendix A of RFC 8452 |

No outside source here gives GCTR on strings that end within a byte. The random vectors cut a stream of counter blocks that an outside AES encrypts.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
