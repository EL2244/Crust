# Vectors for SP 800-38F

| Files | Origin |
|---|---|
| `acvp/` | Every third test of NIST's ACVP vectors for KW and KWP, at commit c719d09ba78c of ACVP-Server |
| `cavp/` | NIST's CAVP vectors for KW and KWP, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `botan/` | Botan's vectors for KWP, from the same package |
| `wycheproof/` | Wycheproof's vectors for AES-WRAP and AES-KWP, at commit 3fa63dd0344a |
| `openssl.vec` | `outside/openssl.py Sp80038f` with OpenSSL 3.0.13, whose initial value is an argument, so that it wraps strings with any first semiblock |
| `text.vec` | The constants, examples and limits in the standard |

No vector comes near the upper limits of Table 1.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
