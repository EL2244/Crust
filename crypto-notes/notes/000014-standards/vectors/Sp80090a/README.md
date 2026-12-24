# Vectors for SP 800-90A

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP-Server, `gen-val/json-files` at commit c719d09ba78c: the three mechanisms, and the derivation functions as SP 800-90B uses them |
| `nss/` | NIST's CAVP files for Hash_DRBG, one with the working states, as redistributed by NSS at commit 5192d65b7ad0, not sampled here |
| `openssl/`, `botan/` | CAVP's vectors for the three mechanisms as OpenSSL gives them (commit 170c90a99158), and for HMAC_DRBG with reseeding as Botan does (a473354ff73b) |
| `boringssl/` | BoringSSL's vectors for CTR_DRBG with the derivation function, at commit 32e349419193 |
| `openssl.vec` | OpenSSL 3.0.13, by `ONLY_OPENSSL=1 tools/random/Sp80090a.py 7 24` |
| `text.vec` | The tables, limits and examples, written from the text |

The library has no TDEA. Its vectors run on a table of the cipher's inputs and outputs, which the converter makes, since they are the only published ones in which a short counter field wraps.

No outside source here gives the statuses of section 9, the error state of 11.4.2, the methods of A.5 or the examples of Appendix B. They are compared with a program written from the text, and section 9 and Appendix B are also proved to agree.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Botan (BSD-2-Clause); BoringSSL (Apache-2.0); OpenSSL (Apache-2.0).
