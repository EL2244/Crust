# Vectors for RFC 5480

| Files | Origin |
|---|---|
| `text.vec` | The identifiers and remarks in Appendix A, the tables of section 4, and the rules of section 3 on all values of the extension |
| `openssl.vec` | Keys on the fifteen curves and parameters of DSA and Diffie-Hellman, by `outside/openssl.py` with OpenSSL 3.0.13 |
| `cryptography.vec` | The Python package cryptography_vectors 50.0.2 |
| `limits.vec` | Limits and refusals, written from the text |
| `sample/` | Lines of `../Sec1/wycheproof/` |
| `../Pkix/pkilint/`, `../Pkix/zlint/` | See [the README there](../Pkix/README.md) |

Of Wycheproof's acceptable cases, those that are not in DER, have explicit parameters or a point of low order are refused.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); ZLint (Apache-2.0); pkilint (MIT).
