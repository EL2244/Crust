# Vectors for RFC 8017

| Files | Origin |
|---|---|
| `text.vec` | The values in 7.1.1, 9.2 and Appendix C, and cases for the requirements and recommendations of 6 to 9, A.2 and B.1 |
| `laboratories/` | RSA Laboratories' vectors for PKCS #1 v1.5 and v2.1, and OAEP vectors in their format, from the Python package cryptography_vectors 50.0.2 |
| `cavp/` | NIST's CAVP files for FIPS 186-2 and 186-3, from the same package |
| `acvp/` | `internalProjection.json` of the RSA and KTS-IFC folders of NIST's ACVP-Server, commit c719d09ba78c |
| `wycheproof/` | Wycheproof, testvectors_v1, commit 3fa63dd0344a |
| `boringssl/` | BoringSSL, commit 32e349419193: keys, signatures on hash values, refusals and least common multiples |
| `openssl.vec` | Identifiers, keys with up to four primes and OAEP parameters, by `outside/openssl.py` with OpenSSL 3.0.13 |
| `limits.vec` | Limits and refusals, written from the text and the readings in `clauses.tsv` |

The ACVP cases for ANSI X9.31, randomized hashing and associated data are skipped. NIST's primitives refuse the representatives 0, 1 and n - 1, which RFC 8017 takes. BoringSSL's cases on its own interface and choice of algorithms are skipped.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); RSA Laboratories (none stated); BoringSSL (Apache-2.0).
