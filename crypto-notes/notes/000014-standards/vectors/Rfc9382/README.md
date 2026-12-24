# Vectors for RFC 9382

| Files | Origin |
|---|---|
| `text.vec` | Section 6, Appendix B and both sides of the conditions in 3.3, 5 and 7 |
| `rfc9383.vec` | The same points, as RFC 9383 prints them |
| `../Rfc9383/matter.json` | Points on and off P-256, and confirmation keys, which draft 01 of RFC 9383 derives as this RFC does |
| `krb5.json` | Values from the tests of SPAKE pre-authentication (RFC 9588) in [krb5](https://github.com/krb5/krb5) at commit 7a4722da9307: the shares and K on edwards25519, P-256, P-384 and P-521 |

Appendix B covers one row of Table 1. For the remaining steps in the others, the random vectors take the groups, KDF and MAC from outside implementations, but not the steps of the protocol.

Terms of the sources: the documents cited (their own terms); krb5 (BSD-2-Clause).
