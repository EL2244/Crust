# Vectors for RFC 9496

| Files | Origin |
|---|---|
| `text.vec` | The examples in the RFC, and four sums of multiples that follow from A.1 and B.1 |
| `rust.vec` | Derivation, decoding and the group operations on pseudorandom inputs, computed by `rust/` with the crates curve25519-dalek 5.1.0 and ed448-goldilocks 0.14.0-pre.10 |
| `libsodium.vec` | The one refused encoding in `test/default/core_ristretto255.c` of [libsodium](https://github.com/jedisct1/libsodium) at commit 640f9c142f6f that the RFC does not list |
| `curve25519-voi.vec` | The values of MAP in `curve/ristretto_test.go` of [curve25519-voi](https://github.com/oasisprotocol/curve25519-voi) at commit 91a58be5f96f, which has them from `ristretto.sage` |
| `fastcrypto/` | Values in `fastcrypto/src/tests/ristretto255_tests.rs` of [fastcrypto](https://github.com/MystenLabs/fastcrypto) at commit a7e883038d2d: derivation from digests of SHA-512, and which strings near 0, p and 2^256 decode |
| `circl/` | `group/decaf448/testdata/decafv1.0_vectors.json` of [CIRCL](https://github.com/cloudflare/circl) at commit c8c168a539c9 (pull request 115): multiples in decaf448 |

Terms of the sources: the documents cited (their own terms); libsodium (ISC); CIRCL (BSD-3-Clause); curve25519-voi (BSD-3-Clause); fastcrypto (Apache-2.0).
