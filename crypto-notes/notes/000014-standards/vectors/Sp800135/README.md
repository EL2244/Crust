# Vectors for SP 800-135

| Files | Origin |
|---|---|
| `text.vec`, `long/text.vec` | The examples in RFCs 2246, 2631, 3414, 3711, 4251, 4253 and 6188, and values next to the bounds of the requirements |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c, with every fourth test for IKE |
| `nss/` | From NSS at commit 5192d65b7ad0, not sampled here: NIST's CAVP files for IKE and TLS, and its tests for Appendix B of RFC 2409 and for IKEv1's `KEYMAT` |
| `openssl/` | OpenSSL's vectors at commit 170c90a99158, with CAVP's for SSH and an SRTCP index of 32 bits. Refusals that the text does not make are left out. |
| `botan/` | Botan's vectors for the PRFs of TLS, at commit a473354ff73b |
| `limits.vec`, `long/limits.vec` | The limits on lengths, rates and widths, computed from the text by `limits.py` |

The vectors for ANS X9.63 are run under SEC 1. A line for MD5 carries the digests that it needs, computed by Python's hashlib.

In NIST's files an HMAC key in IKE that is not a whole number of bytes is filled with zeros ([ACVP issue 907](https://github.com/usnistgov/ACVP/issues/907)), and the converter does the same. The fields of OtherInfo in ANS X9.42 have their octets right after the tag and length ([ACVP-Server issue 291](https://github.com/usnistgov/ACVP-Server/issues/291)), so these tests run `KM` and not `KEK`. The groups for SRTP that give no rate are left out.

The tests for SP 800-108 without a counter serve for `P_hash` and for IKEv1's `KEYMAT`. No outside source here has vectors for `Ke` or `childKeys`.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Botan (BSD-2-Clause); OpenSSL (Apache-2.0).
