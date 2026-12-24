# Vectors for SP 800-56B

| Files | Origin |
|---|---|
| `acvp/` | `internalProjection.json` for KAS-IFC and KAS-IFC-SSC from NIST's ACVP-Server, commit c719d09ba78c |
| `../Rfc8017/`, `../Fips186/`, `../Sp80056a/` | The files for KTS-IFC, the decryption primitive, key generation, OAEP and key confirmation |
| `openssl.vec` | The output of `outside/openssl.py` with OpenSSL 3.0.13 |
| `text.vec` | The tables of the text, and values next to their bounds |

Every key in NIST's files is also validated. NIST's files put the ciphertext or nonce after a party's identifier in FixedInfo, and the identifier alone in the additional input of KTS-OAEP. OpenSSL's estimate of security strength is taken only away from the lengths at which it caps the value (7680 and 15360 bits) or rounds with less precision.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); RSA Laboratories (none stated); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
