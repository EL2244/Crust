# Vectors for the second text of SP 800-90A

| Files | Origin |
|---|---|
| `acvp.vec` | One test for each primitive and kind of reseeding, from `internalProjection.json` for ctrDRBG, hashDRBG and hmacDRBG (SP800-90Ar1) of NIST's ACVP-Server, commit c719d09ba78c, in the format `acvp-drbg-second-one` |
| `../Sp80090a/` | All tests for AES and the hash functions in `acvp/`, `nss/`, `openssl/`, `botan/` and `boringssl/` |
| `openssl.vec` | `openssl.py` with OpenSSL 3.0.13: empty and short inputs, and outputs that end within a block |
| `scripts.vec` | `tools/random/Sp80090aSecond.py 90 4` with cryptography 51.0.1: statuses, handles, counters and Appendix B |
| `edges.vec` | The limits in the tables and the examples in the text |

No outside source here has vectors for the statuses, the error state, A.5 or Appendix B.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST).
