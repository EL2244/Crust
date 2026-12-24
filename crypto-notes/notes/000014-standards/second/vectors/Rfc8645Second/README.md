# Vectors for the second text of RFC 8645

| Files | Origin |
|---|---|
| `text.vec` | The constants and examples of the text, and the ends of the ranges. The two examples of external re-keying with AES-256 do not follow 5.2.1 and 5.3.1, and the file says what is taken from them. |
| `../Sp80038d/`, `sample/` | Wycheproof's vectors and every fifth of NIST's CAVP vectors for GCM, those with nonces of 96 bits |

The examples of the text have blocks of 128 bits only. No outside source here has other block sizes or strings that end within a byte, and the random vectors compute them step by step in [Python](../../tools/random/Rfc8645Second.py).

Terms of the sources: the documents cited (their own terms); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
