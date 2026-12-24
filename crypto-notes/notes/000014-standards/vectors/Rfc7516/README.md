# Vectors for RFC 7516

| Files | Origin |
|---|---|
| `appendices.json` | The values in Appendices A and B |
| `rfc7517.json` | The values in RFC 7517, Appendices A, B and C, without C.7 (erratum 6907) |
| `jwcrypto.json` | Computed by `outside/jwcrypto_vectors.py` with the Python package jwcrypto 1.6.1 |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a |

No outside source here covers a substituted CEK, recipients that differ in "enc" or section 9. For these there is only `tools/random/Rfc7516.py`, which follows the same text.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)).
