# Vectors for RFC 9381

| Files | Origin |
|---|---|
| `appendix.txt` | Appendices A and B of the RFC |
| `text.vec` | Both sides of the conditions in 3.1, 3.2 and 7.10, and the levels of 7.2 and 7.3 |
| `go.vec` | `go/main.go` with curve25519-voi at commit 1f23a7beb09a: ECVRF-EDWARDS25519-SHA512-ELL2, with changed proofs, strings that are not reduced and points that have a component of small order |
| `go/torsion.txt` | Inputs for the last of these, made by `forge` in `tools/random/Rfc9381.py` |
| `ark/` | ECVRF-P256-SHA256-TAI from davxy/ark-vrf: `data/vectors/secp256r1_sha-256_tai_ietf.json` at tag v0.2.2, with the empty salt, and `data/secp256_sha256_tai_ietf_vectors.json` at commit 6b07f6fbd1ae. Proofs that cover additional data, an extension of that library, are to be refused |
| `akd/` | ECVRF-EDWARDS25519-SHA512-TAI from facebook/akd at commit 43a60ccf7dfd: the files in `examples/src/test_vectors`, and the distinct `ValueState` records of those in `examples/src/fixture_generator/examples`. The inputs are BLAKE3 digests, which the converter computes, and the files give half of each output |
| `cardano/` | ECVRF-EDWARDS25519-SHA512-ELL2 from `cardano-crypto-praos/test_vectors` of IntersectMBO/cardano-base at commit 0e09588551fc. These proofs have U and V in place of c |

For ECVRF-P256-SHA256-SSWU and the three ciphersuites on RSA the only outside values are those of the appendices. Their refusals and salts, those of ECVRF-EDWARDS25519-SHA512-TAI, and the end of the loop in 5.4.1.1 are tested by `tools/random/Rfc9381.py` alone, which follows the same text.

Terms of the sources: the documents cited (their own terms); facebook/akd (MIT OR Apache-2.0); ark-vrf (MIT); cardano-base (Apache-2.0).
