# Vectors for RFC 4493

| Files | Origin |
|---|---|
| `text.vec` | The examples in the RFC, and the first with a shorter MAC |
| `sample/`, `../Sp80038b/` | The cases with AES-128 among the vectors for SP 800-38B |
| `cavp/` | NIST's CAVP vectors for the verification of CMAC with AES-128, as redistributed by BoringSSL at commit 32e349419193 |
| `botan/` | Botan's vectors for CMAC, of which those with AES-128 are run, from `src/tests/data` at commit a473354ff73b |
| `libtomcrypt/` | The section on AES of LibTomCrypt's `notes/omac_tv.txt` at commit dec63c00207d: every length up to two blocks |
| `rooterberg/` | Rooterberg's vectors for AES-CMAC with MACs of 128 and 96 bits, at commit d446fbab802c, not sampled here |

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); Botan (BSD-2-Clause); CAVP (NIST); BoringSSL (Apache-2.0); LibTomCrypt (Unlicense).
