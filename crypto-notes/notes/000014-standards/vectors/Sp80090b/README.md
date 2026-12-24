# Vectors for SP 800-90B

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP-Server, `gen-val/json-files` at commit c719d09ba78c: CBC-MAC. The files on the derivation functions are under SP 800-90A. |
| `nist/` | The results that NIST's SP800-90B_EntropyAssessment keeps for its samples, at commit 87c104d0ed4c: the initial estimate |
| `lrng/` | Four cutoffs in LRNG, at commit ee8cd40e7a65, not sampled here |
| `wolfssl/` | The cutoffs of the adaptive proportion test in wolfSSL, at commit 72c249542e39, not sampled here: windows of 1 to 512 samples, H = 1, α = 2^-30 and 2^-38 |
| `jitterentropy.txt`, `jitterentropy/` | jitterentropy-library at commit 4e8fe9964d8e: the values of CRITBINOM in its cutoffs, which use 511 trials, below its cap of 512, and time stamps with the verdicts of the two health tests |
| `libraries.vec` | Cutoffs in BoringSSL (32e349419193) and jitterentropy-library, and examples in the documentation of KeyPair Consulting's Theseus (b425767716b3) |
| `text.vec` | The examples, Table 2 and the limits, written from the text |

No outside source here gives vectors for the sanity check, the restart tests or the entropy of conditioned outputs. They are compared with a program written from the text, which counts over whole runs and windows and computes with 80 decimal digits.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); jitterentropy-library (BSD-3-Clause OR GPL-2.0-only); BoringSSL (Apache-2.0); Theseus (BSD-3-Clause); SP800-90B_EntropyAssessment (NIST).
