# Vectors for RFC 8645

| Files | Origin |
|---|---|
| `text.vec` | The constants and examples of the text. Two examples with AES-256 differ from the definitions, and the file says how they are used. |
| `limits.vec` | The ranges of the parameters and the maximum sizes, written from the text |
| `../Sp80038d/` | The published vectors for GCM with nonces of 96 bits, on which GCM-ACPKM with one section is GCM |

The examples have n = 128 only. For other block sizes, the random vectors come from a second rendering of the text in [Python](../../tools/random/Rfc8645.py) and not from an outside implementation.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
