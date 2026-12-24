# Vectors for RFC 7515

| Files | Origin |
|---|---|
| `appendices.json` | The values in Appendices A, B, C and E |
| `jwcrypto.json` | Computed by `../Rfc7516/outside/jwcrypto_vectors.py` with the Python package jwcrypto 1.6.1 |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a |

The random values of a signature are recovered with the private key, so that creation runs on these files too. Wycheproof's cases 367 and 370 are the same string as the valid case 357 ([issue 236](https://github.com/C2SP/wycheproof/issues/236)) and run as valid. Cases that turn on RFC 7517, on a flawed key generator or on a library's base64 decoder are left out. `tools/convert/Rfc7515.py` lists them. In an invalid case, the application accepts only the "alg" of the key.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)).
