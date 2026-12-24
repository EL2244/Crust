# Vectors for the second text of RFC 9881

`tools/key-formats-second.py` writes these files.

| Files | Origin |
|---|---|
| `text.vec` | The keys of Appendix C, variants of them, Table 2 and all sets of key usage bits |
| `long.vec` | The certificates of C.3. Wycheproof at commit 3fa63dd0344a: `mldsa_*_sign_seed` and `mldsa_44_verify` |
| `../Pkix/hackathon/`, `../Pkix/pkits/`, `../Pkix/pkilint/`, `../Pkix/zlint/`, `../Pkix/boringssl/` | See [the README there](../../../vectors/Pkix/README.md) |

Terms of the sources: the documents cited (their own terms); BoringSSL (Apache-2.0); pqc-certificates (IETF Trust, BCP 78); ZLint (Apache-2.0); pkilint (MIT); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)).
