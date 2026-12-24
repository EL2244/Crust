# Vectors for the second text of RFC 8017

| Files | Origin |
|---|---|
| `text.vec` | The encodings printed in 9.2 and Appendix C, by `tools/rfc8017-second.py` |
| `openssl.vec` | Object identifiers from OpenSSL 3.0.13, by the same tool |
| `edges.vec` | Refusals and the ends of each domain, written from the text and X.690, by the same tool |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a, with three keys of three primes |
| `rsalabs/`, `cavp/` | RSA Laboratories' vectors for PKCS #1 and NIST's for FIPS 186-2, from the Python package cryptography_vectors 50.0.2 |

No published key has more than three primes. The random vectors have up to seven, and up to five from OpenSSL.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); RSA Laboratories (none stated).
