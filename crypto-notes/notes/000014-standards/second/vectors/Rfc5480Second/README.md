# Vectors for the second text of RFC 5480

`tools/key-formats-second.py` writes these files.

| Files | Origin |
|---|---|
| `text.vec` | The identifiers, types and tables of the text, and all sets of key usage bits |
| `signatures.vec` | Wycheproof at commit 3fa63dd0344a: signatures from `ecdsa_secp384r1_sha384_test.json` |
| `published.vec` | NIST's ACVP vectors at commit c719d09ba78c: three keys for each curve from ECDSA-KeyVer. Wycheproof at commit 3fa63dd0344a: public keys from `ecdh_secp256r1`, `ecdh_secp521r1` and `ecdh_sect283k1` |

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); ACVP-Server (NIST).
