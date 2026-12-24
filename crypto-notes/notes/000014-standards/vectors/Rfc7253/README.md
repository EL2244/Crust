# Vectors for RFC 7253

| Files | Origin |
|---|---|
| `text.vec`, `iterated.txt` | Appendix A, and the examples, constants and limits in the text |
| `openssl/` | OpenSSL's vectors for OCB and those of ocb-test-vectors for longer nonces, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `rooterberg/` | Rooterberg's vectors for OCB with three lengths of key and tag and two of the nonce, at commit d446fbab802c, not sampled here |
| `go-crypto.vec` | The random vectors in the tests of ProtonMail/go-crypto at commit 7537b30ff8aa |

No outside source here gives OCB on strings that end within a byte, or with tags of fewer than 64 bits. The random vectors take these from a short Python function over an outside AES, which is compared with outside implementations of OCB on bytes.

Terms of the sources: the documents cited (their own terms); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); ProtonMail/go-crypto (BSD-3-Clause).
