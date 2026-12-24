# Vectors for RFC 9807

| Files | Origin |
|---|---|
| `appendix.txt` | Appendix C of the RFC |
| `text.vec` | Both sides of the conditions in 3.1, 5, 6.1, 6.3.2.2, 7, 8, 9.2 and B.1 |
| `argon2id.vec` | The last step of a login and one value of `Stretch` for the two configurations with Argon2id, two of the lines of `tools/random/Rfc9807.py 1 1 Argon2id`. Each takes 3 GB of memory. |
| `opaque-ke/` | The 20 vectors for `TRIPLE_DH` among the constants in `src/tests/full_test_vectors.rs` of [opaque-ke](https://github.com/facebook/opaque-ke) at commit bc588b149ecc: four OPRFs with five groups. The source takes the hash function of the key exchange from the group, and seeds as long as private keys. Where the two hash functions differ, the key exchange is left out, and for P-384 and P-521 the steps that derive a key pair from Nseed bytes. |
| `hofmann/` | The constants in `OpaqueCrossImplVectorsTest.java` of [hofmann-elimination](https://github.com/codeheadsystems/hofmann-elimination) at commit 8cce0ec9b0e5: runs with P-384, P-521 and ristretto255, and the changed messages that the same file expects to be refused |

The appendix and the last two sources have the identity as their KSF. For the KSFs of section 7, further refusals, the repetition in 4.1.2, a backup without the password (10.13) and B.1 there is only `tools/random/Rfc9807.py`, which follows the same text.

Terms of the sources: the documents cited (their own terms); opaque-ke (MIT OR Apache-2.0); hofmann-elimination (Apache-2.0).
