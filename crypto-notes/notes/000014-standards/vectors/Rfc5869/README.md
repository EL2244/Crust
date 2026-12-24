# Vectors for RFC 5869

| Files | Origin |
|---|---|
| `text.vec` | Appendix A, and the recommendations of 3.1 and 3.3 |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c: the tests of HKDF for SP 800-56C |
| `generated.vec` | An output of 1200 octets from the Python package cryptography_vectors 50.0.2 |
| `limits.vec` | The limits on lengths, written from the text |

No outside source here refuses a PRK of fewer than HashLen octets.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
