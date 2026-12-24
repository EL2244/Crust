# Vectors for RFC 9458

| Files | Origin |
|---|---|
| `text.vec` | Appendix A, the range of ASCII, the strings of sections 4.3 to 4.6 and 9, the range in Figure 2, and lines on both sides of the requirements |
| `quiche.json` | Values from the tests of [QUICHE](https://github.com/google/quiche) at commit 0687d6457df8: requests and responses with AES-256-GCM, refused requests, configurations and their collections. Collections without length prefixes, and refusals for want of a supported algorithm, are left out. |

These files have two ciphersuites, both with X25519 and HKDF-SHA256. For the rest there is `tools/random/Rfc9458.py`, which takes HPKE and the primitives from outside libraries and follows the same text in composing them.

Terms of the sources: the documents cited (their own terms); QUICHE (BSD-3-Clause).
