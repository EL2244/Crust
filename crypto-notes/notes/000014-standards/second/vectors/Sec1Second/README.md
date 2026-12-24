# Vectors for the second text of SEC 1

`tools/nist-curves-second.py` writes these files. The arithmetic of this text is slow, so few vectors multiply points over the larger binary fields.

| Files | Origin |
|---|---|
| `text.vec` | The tables, sizes and object identifiers of the text, and the seeds of SP 800-186 |
| `acvp*.vec` | NIST's ACVP vectors for ECDSA, cofactor Diffie-Hellman, MQV and the key derivation function, in part |
| `cavp.vec` | NIST's CAVP vectors for the key derivation function and compressed points, from cryptography_vectors 50.0.2, in part |
| `wycheproof*.vec` | Wycheproof's ECDH vectors for P-224, P-256, K-283 and B-283, in part |
| `openssl*.vec` | Domain parameters, keys and their encodings from OpenSSL 3.0.13, and altered parameters |

There are no published vectors for ECIES, point selection or self-signing.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
