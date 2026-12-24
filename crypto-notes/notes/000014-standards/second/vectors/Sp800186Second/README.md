# Vectors for the second text of SP 800-186

`tools/nist-curves-second.py` writes these files. The arithmetic of this text is slow, so few vectors multiply points over the larger binary fields.

| Files | Origin |
|---|---|
| `text.vec` | The values that the text prints in a second form, its seeds, conversion rows and examples |
| `maps.vec` | The maps of Appendix B on multiples of the base points, each computed on its own curve in Python |
| `openssl.vec` | The parameters of the binary curves in OpenSSL 3.0.13 |
| `acvp*.vec` | NIST's ACVP vectors for ECDSA key generation and validation, EdDSA key validation and cofactor Diffie-Hellman, in part |

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST).
