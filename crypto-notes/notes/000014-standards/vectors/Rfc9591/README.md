# Vectors for RFC 9591

| Files | Origin |
|---|---|
| `appendix.txt` | Appendix E of the RFC |
| `text.vec` | Both sides of the conditions in 4.1, 5 to 6, 7.6 and C |
| `noble.vec`, `noble-weierstrass.vec` | Key generation, signing and verification with up to five participants, computed by `noble/` with the npm package @noble/curves 2.4.0. The second file has the lines for P-256 and secp256k1. |
| `zcash/` | The files in `frost-*/tests/helpers` of [ZcashFoundation/frost](https://github.com/ZcashFoundation/frost) at commit 0966bd1529aa: signing with 3 and with 257 participants, elements and scalars, and of `vectors_dkg.json` the sharing of secrets, which is that of Appendix C |
| `../Rfc8032/cctv/` | `ed25519/ed25519vectors.json` of [CCTV](https://github.com/C2SP/CCTV) at commit b88c4b206254. The expected results follow from its flags by 6.1: an element is canonical and has no component of low order, and verification multiplies by the cofactor. |

Terms of the sources: the documents cited (their own terms); ZcashFoundation/frost (MIT OR Apache-2.0); CCTV ed25519 (BSD-3-Clause).
