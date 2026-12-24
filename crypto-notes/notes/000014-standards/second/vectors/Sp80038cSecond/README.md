# Vectors for the second text of SP 800-38C

| Files | Origin |
|---|---|
| `text.vec`, `example4.txt` | The examples in the standard, and the ends of each range |
| `cavp.vec` | Evenly spaced lines of NIST's CAVP vectors for CCM, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `acvp.vec` | Evenly spaced lines of NIST's ACVP-AES-CCM-1.0, at commit c719d09ba78c |
| `wycheproof.vec` | Evenly spaced lines of Wycheproof's vectors for AES-CCM, at commit 3fa63dd0344a |

The complete files are read from the folders of the first texts. No outside source here gives CCM on strings that end within a byte. The random vectors compute it from an outside AES.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
