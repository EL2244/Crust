# Vectors for FIPS 197

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP vectors for ECB, with the Monte Carlo tests, from ACVP-Server at commit c719d09ba78c |
| `cavp/` | NIST's CAVP known-answer and multi-block vectors for ECB, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `text.vec` | The examples and tables in the standard, with Appendices A and B |
| `openssl.vec` | `tools/random/Fips197.py 197 30` with OpenSSL 3.0.13: both key schedules, and the three ciphers under arbitrary schedules |

No outside source here gives a number of rounds other than 10, 12 and 14.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
