# Vectors for the second text of RFC 8032

| Files | Origin |
|---|---|
| `rfc.vec` | The 21 vectors of section 7, by `tools/convert/Rfc8032Second.py` |
| `edges.vec` | The inputs of erratum 7031, empty contexts and the ends of each domain |
| `acvp.vec` | NIST's ACVP vectors at commit c719d09ba78c: every third of EDDSA-SigGen and all of EDDSA-SigVer |
| `wycheproof.vec` | Wycheproof at commit 3fa63dd0344a: `ed25519_test.json` and `ed448_test.json` |

CCTV's signatures are those of `vectors/Rfc8032/`.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); CCTV ed25519 (BSD-3-Clause).
