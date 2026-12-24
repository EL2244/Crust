# Vectors for RFC 7748

| Files | Origin |
|---|---|
| `text.vec`, `iterated.vec`, `million.vec` | The parameters and examples in the RFC, and both sides of the conditions in 3 and 5. `million.vec` takes over an hour and is in no set of `sources.tsv` |
| `wycheproof/` | `x25519_test.json` and `x448_test.json` of Wycheproof at commit 3fa63dd0344a |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c |
| `pari.vec` | `tools/random/Rfc7748.py 7748 60` with cypari 2.5.7, without repeated lines and those for X25519 and X448: the ladder and Appendix A on small primes |

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)).
