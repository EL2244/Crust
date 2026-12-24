# Vectors for the second text of SP 800-90C

| Files | Origin |
|---|---|
| `acvp.vec` | The shortest test of each group for ctrDRBG, hashDRBG and hmacDRBG (SP800-90Ar1) and for the three conditioning components, from `internalProjection.json` of NIST's ACVP-Server, commit c719d09ba78c, in the formats `second-rbg2-first` and `second-conditioning-first` |
| `../Sp80090a/acvp/` | All tests for these DRBGs and the derivation functions |
| `scripts.vec` | `tools/random/Sp80090cSecond.py 90 12 limit`: the constructions, Appendix B and the limit of 2^17 bits |
| `edges.vec` | The tables, figures and examples in the text |

No outside source here has vectors for the constructions. A test of a DRBG serves as a test of RBG2.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST).
