# Vectors for RFC 7914

| Files | Origin |
|---|---|
| `text.vec`, `long/`, `fast/` | Sections 8 to 13. The text does not give the key that 13 encrypts, which is its decryption under the printed derived key. |
| `pyca/` | An encrypted private key from the Python package cryptography_vectors 50.0.2 |
| `botan/` | Botan's vectors, at commit a473354ff73b: r up to 64 and p up to 128 |
| `scrypt-js/` | The vectors of ricmoo/scrypt-js at commit 3f106c1ba13a: long passwords and salts |
| `rooterberg/` | Rooterberg's vectors for scrypt and for keys encrypted as in 7, at commit d446fbab802c, not sampled here. Of the damaged keys, those with an intact outer structure run as refusals |
| `limits.vec` | The ranges of the parameters, recommendations and refusals, written from the text |

Each line with N = 2^20 needs about 3 GiB of memory.

Terms of the sources: the documents cited (their own terms); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); scrypt-js (MIT).
