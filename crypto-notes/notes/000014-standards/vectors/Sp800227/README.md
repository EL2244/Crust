# Vectors for SP 800-227

The publication has no test vectors.

| Files | Origin |
|---|---|
| `text.vec` | Table 1, requirements and failures, written from the text |
| `acvp/KAS-KC-Sp800-56.json` | NIST's ACVP file on key confirmation in SP 800-56A and 56B, for its tags with CMAC and KMAC on given data |
| `../Fips203/acvp/` | NIST's ACVP files for ML-KEM |
| `../Sec1/acvp/`, `../Sp80056b/acvp/` | NIST's ACVP cases for the schemes under ECDH-KEM and RSASVE-KEM |
| `../Sp80056c/acvp/` | NIST's ACVP file on one-step derivation without a counter, which is Equation 15 with concatenation |
| `boringssl/xwing_tests.txt` | `crypto/evp/test` of BoringSSL, commit 32e349419193: X-Wing, the example in 4.6, as a composite KEM of 4.6.1 |

`tools/random/Sp800227.py` compares the MAC algorithms, ECDH-KEM and ML-KEM with outside implementations. The other constructions and the protocols have none, and it computes them from the prose of the text.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); BoringSSL (Apache-2.0).
