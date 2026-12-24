# Vectors for the second text of RFC 9909

`tools/key-formats-second.py` writes these files.

| Files | Origin |
|---|---|
| `text.vec` | The identifiers, Table 1, the keys of Appendix C and all sets of key usage bits |
| `long.vec` | The certificate of C.3. NIST's ACVP vectors at commit c719d09ba78c: cases of SLH-DSA-sigGen with the empty context |
| `../Pkix/hackathon/`, `../Pkix/pkits/`, `../Pkix/pkilint/`, `../Pkix/boringssl/` | See [the README there](../../../vectors/Pkix/README.md) |

Terms of the sources: the documents cited (their own terms); BoringSSL (Apache-2.0); pqc-certificates (IETF Trust, BCP 78); ACVP-Server (NIST).
