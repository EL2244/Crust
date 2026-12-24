# Vectors for RFC 6979

| Files | Origin |
|---|---|
| `text.vec`, `text-long.vec` | A.1 with its intermediate values, and all of A.2 (format `rfc6979-text`), divided by the size of the curve, and cases for each condition of 2.1, 3.5 and 3.6 and for signatures from a hash value |
| `acvp/` | NIST's ACVP vectors for deterministic ECDSA, commit c719d09ba78c, without the groups that randomize the message |
| `cavp/` | NIST's CAVP files SigGen.txt for FIPS 186-3, which give k, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `cctv/` | `RFC6979/README.md` of C2SP's CCTV, commit b88c4b206254, not sampled here: a message for which the first candidate for k on P-256 is out of range |
| `java.vec` | Signatures by the sample code of A.3, called from `java/Lines.java` on OpenJDK 21 |
| `ecdsa.vec` | `tools/random/Rfc6979.py 6979 20 ecdsa` with the Python package ecdsa 0.19.2: curves so small that r or s can be zero, and additional data |

The document does not give the curves, which are taken from SP 800-186. No outside source here gives secret data of another length than the key, or a hash function whose limit a test can reach. Those lines come from the steps of 3.2 as the random script writes them out.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
