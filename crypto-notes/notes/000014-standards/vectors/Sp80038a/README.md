# Vectors for SP 800-38A

| Files | Origin |
|---|---|
| `appendixF.txt`, `text.vec` | The examples in the standard, and cases at its limits |
| `acvp/` | NIST's ACVP vectors, from ACVP-Server at commit c719d09ba78c |
| `cavp/`, `tdes/` | NIST's CAVP vectors for the modes with AES and with TDEA, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `rfc3686/` | The examples of RFC 3686, from the same package |
| `wycheproof/` | Wycheproof's vectors for AES-CBC, at commit 3fa63dd0344a |

Wycheproof's cases with wrong padding are left out, since that padding is not in the standard.

A cipher with 64-bit blocks enters as a table. The converter finds the input blocks that a case needs, and an outside implementation gives the output blocks. The examples of Appendix F also run with their printed blocks as the cipher, which checks the input blocks of each mode. The Monte Carlo loop belongs to the validation system and is in the runner.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
