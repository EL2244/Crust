# Vectors for the second text of RFC 6979

| Files | Origin |
|---|---|
| `rfc-*.vec` | The 170 signatures of A.2, and 43 of their values k again for 3.3, by `tools/rfc6979-second.py`, with the curves' parameters from OpenSSL 3.0.13 |
| `text.vec` | The values of A.1, and each refusal |
| `acvp.vec` | NIST's ACVP vectors at commit c719d09ba78c: every 44th of DetECDSA-SigGen, from the 34th on |
| `../Rfc6979/cctv/` | The signature there |

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST).
