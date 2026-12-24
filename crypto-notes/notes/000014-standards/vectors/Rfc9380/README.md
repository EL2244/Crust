# Vectors for RFC 9380

| Files | Origin |
|---|---|
| `appendix.txt` | The vectors in Appendices J and K of the RFC |
| `text.vec` | Both sides of the conditions in 2.1, 3.1, 5.3.1, 5.3.4, 6.1, 6.6.3, 6.8.1, 7, 8, 8.10 and 10.7 |
| `wycheproof/` | `bls_hash_to_g2_test.json` of Wycheproof at commit 3fa63dd0344a |
| `denominators.vec` | Computed by `denominators.py` with cypari 2.5.7 |
| `steps.vec` | `steps.py RFC`: results of the numbered steps in Appendices D, F, G and I, which the program reads from the text and runs |
| `go.vec` | Suites, expanders and the Shallue-van de Woestijne mapping on pseudorandom inputs, computed by `go/` with circl 1.6.5 and gnark-crypto 0.22.0 |
| `rust.vec` | Suites on pseudorandom inputs, computed by the two programs in `rust/` with curve25519-dalek 5.1.0, ed448-goldilocks 0.14.0-pre.10, and k256, p256, p384 and p521 0.14.0 |
| `botan/` | `src/tests/data/pubkey/ec_h2c.vec` of Botan at commit a473354ff73b, and five curves from its `src/build-data/ec_groups.txt` |
| `besu/` | The mappings of EIP-2537 for BLS12-381, from `gnark/src/test/resources/` of besu-native at commit be1d9669c018 |
| `ethereum/` | The values for 0, p - 1 and inputs that give the identity, in the tests of these mappings in Ethereum's execution-specs at commit c6b189512483 |
| `zkcrypto/` | The values in `test_simple_swu_expected` of the crate bls12_381 at commit 24f6b89ce906, with the three exceptional inputs for G1 |
| `constantine/` | The files for the Shallue-van de Woestijne method in `tests/protocol_hash_to_curve/` of Constantine at commit fef3be67f903 |
| `noble/` | BLS signatures in G1 and G2, from `test/vectors/bls12-381/` of noble-curves at commit e7cbec65a639 |
| `monocypher/` | `tests/gen/vectors/elligator_dir` of Monocypher at commit cb85237e5c14 |

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); Botan (BSD-2-Clause); besu-native (Apache-2.0); noble-curves (MIT); Constantine (MIT OR Apache-2.0); Monocypher (BSD-2-Clause OR CC0-1.0); execution-specs (CC0-1.0); bls12_381 (MIT OR Apache-2.0).
