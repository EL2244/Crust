# Vectors for SP 800-108

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c |
| `cavp/` | NIST's CAVP vectors for counter mode, as redistributed by the Python package cryptography_vectors 50.0.2, and for the other two modes, as redistributed by Bouncy Castle (bc-csharp, commit b9c0074fb1b1) |
| `botan/` | Botan's vectors for the three modes with a label, a context and a length, at commit a473354ff73b |
| `openssl/` | OpenSSL's vectors for KMAC, at commit 170c90a99158 |
| `limits.vec` | The limits on lengths, the requirements of sections 5 and 6 and an instance of Appendix B, written from the text |

The standard has no examples. The cases with Triple DES are left out. NIST's vectors give the fixed input data as one string, and those with a zero octet are read in the printed order. No outside source here has a counter that repeats, a counter whose length is not a multiple of 8, or the guards of 4.1 and 4.2, which the random vectors compose from outside functions.

Terms of the sources: ACVP-Server (NIST); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); OpenSSL (Apache-2.0); bc-csharp (MIT).
