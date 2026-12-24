# Vectors for RFC 9497

| Files | Origin |
|---|---|
| `appendix.txt` | Appendix A of the RFC |
| `noble.vec`, `noble-weierstrass.vec` | Runs of the three protocols with batches of up to three inputs, and changed messages, computed by `noble/` with the npm package @noble/curves 2.4.0. The second file has the lines for P-256, P-384 and P-521. |
| `text.vec` | Cases on both sides of each condition that the text states in words |
| `swift-crypto/` | `OPRFVectors-edgecases.json` of [swift-crypto](https://github.com/apple/swift-crypto) at commit c6588776c402. The six cases with a wrong proof are used; the other six are examples of Appendix A with another expected output. |
| `libsodium/` | The values of `test_data` in `test/default/core_ristretto255_h2c.c` of [libsodium](https://github.com/jedisct1/libsodium) at commit 640f9c142f6f |

Terms of the sources: the documents cited (their own terms); libsodium (ISC); swift-crypto (Apache-2.0).
