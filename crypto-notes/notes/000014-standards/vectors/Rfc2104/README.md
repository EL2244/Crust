# Vectors for RFC 2104

| Files | Origin |
|---|---|
| `rfc/` | The test cases of RFC 2202 (SHA-1) and RFC 4231, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `truncated.vec` | The truncated test cases of the same RFCs |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c |
| `text.vec` | The vectors in the appendix, for MD5, the lengths of 3 and 5, and the named functions on a test case of RFC 2202 |
| `table.vec` | RFC 2202 (MD5), RFC 2286 (RIPEMD-160) and Wycheproof (SM3) |
| `limits.vec` | The limits on lengths, written from the definitions |

For MD5, RIPEMD-160 and SM3 each line carries the digests that it needs, computed by Python's hashlib.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
