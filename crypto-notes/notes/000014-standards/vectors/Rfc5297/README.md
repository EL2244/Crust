# Vectors for RFC 5297

| Files | Origin |
|---|---|
| `text.vec` | The examples of Appendix A with their intermediate values, and the constants and limits in the text |
| `openssl/` | OpenSSL's vectors for AES-SIV, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `botan/` | Botan's vectors for AES-SIV, most of them from cryptomator/siv-mode, with NIST's examples for the longer keys, from `src/tests/data` at commit a473354ff73b |
| `rooterberg/` | Rooterberg's vectors for AES-SIV with a nonce, without one, and without associated data, at commit d446fbab802c, not sampled here |
| `wycheproof/` | Wycheproof's vectors for AES-SIV, with and without a nonce, at commit 3fa63dd0344a |

No outside source here gives SIV on strings that end within a byte, or S2V on no strings. The random vectors take these from a short Python function over an outside AES, which is compared with an outside SIV on bytes.

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause).
