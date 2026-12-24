# Vectors for RFC 8032

| Files | Origin |
|---|---|
| `text.vec` | Section 7, and the statements of sections 2 and 8.6 that give values, and cases for the recommendations of 3, 5.1, 8.3 and 8.5 |
| `code.vec` | `code.py RFC ERRATA 8032 12`: results of the code in section 6 and Appendix A, also on the twelve signatures of erratum 7031 |
| `sign.input` | The file that 7.1 and Appendix B cite, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c |
| `cctv/` | `ed25519/ed25519vectors.json` of C2SP's CCTV, commit b88c4b206254: points of low order, and encodings that are not canonical |

The verdicts on CCTV's signatures follow from their flags. The flag for the plain equation is set with k reduced, so it is used for section 6, and for 5.1.7 only where the reduction changes nothing.

No outside source here gives section 3 for other parameters than those of section 5, or the plain equation with k not reduced. The expected values come from `tools/random/Rfc8032.py` and from the classes of Appendix A.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); CCTV ed25519 (BSD-3-Clause).
