# Vectors for RFC 8018

| Files | Origin |
|---|---|
| `pyca/` | The vectors of RFC 6070 and encrypted private keys, from the Python package cryptography_vectors 50.0.2 |
| `wycheproof/`, `../Sp80038a/wycheproof/` | Wycheproof, testvectors_v1, commit 3fa63dd0344a |
| `../Sp800132/acvp/` | NIST's vectors for PBKDF |
| `rfc9879.vec` | The codes, messages and identifiers in the PKCS #12 files of RFC 9879, Appendix A |
| `openssl.vec` | Object identifiers, by `outside/openssl.py` with OpenSSL 3.0.13 |
| `limits.vec` | Limits and refusals, written from the text |

The document has no vectors of its own. MD2, MD5, DES, Triple DES and RC2 enter as tables of their values, from PyCryptodome. No outside source here has RC5-CBC-Pad.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
