# Vectors for the second text of RFC 8410

`tools/key-formats-second.py` writes these files.

| Files | Origin |
|---|---|
| `text.vec` | The examples of sections 4, 7, 10 and Appendix A, variants of them, and all sets of key usage bits |
| `wycheproof.vec` | Wycheproof at commit 3fa63dd0344a: `x25519_asn`, `x448_asn`, and public keys from `ed25519` and `ed448` |
| `../Pkix/pkilint/`, `../Pkix/boringssl/` | See [the README there](../../../vectors/Pkix/README.md) |

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); BoringSSL (Apache-2.0); pkilint (MIT).
