# Vectors for the second text of RFC 10032

| Files | Origin |
|---|---|
| `rfc.vec` | Appendix A, by `tools/rfc10032-second.py` |
| `wycheproof/` | Wycheproof's vectors for AEGIS-128L and AEGIS-256, at commit 3fa63dd0344a |
| `text.vec` | The constants and tables in the text, and the ends of each domain |
| `../Rfc10032/libsodium/` | The values from libsodium for the first text |

No published vector has a string that ends within a byte, a degree other than 2 or 4, or a stream without a nonce. The random vectors have these, computed with Python's integers.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)).
