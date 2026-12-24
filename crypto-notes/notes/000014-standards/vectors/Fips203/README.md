# Vectors for FIPS 203

| Files | Origin |
|---|---|
| `acvp/` | `internalProjection.json` of the three folders for ML-KEM in NIST's ACVP-Server, commit c719d09ba78c |
| `wycheproof/` | Wycheproof, testvectors_v1, commit 3fa63dd0344a |
| `cctv/` | The folders `intermediate`, `modulus`, `strcmp` and `unluckysample` for ML-KEM in C2SP's CCTV, commit b88c4b206254 |
| `kat/` | The first 5 of the 1000 known answers in each ML-KEM file of the Python package cryptography_vectors 50.0.2 |
| `checks.vec` | The lines of the formats `acvp-mlkem-first` and `acvp-mlkem-parts` for ML-KEM-512, which take each check both ways |
| `text.vec` | The values in the standard |

The format `acvp-mlkem-parts` derives cases for K-PKE, a failing generator and the key pair check from ACVP's keys. CCTV's files follow the draft of the standard, which derives ρ and σ from d alone. They are used from ρ and σ on, where the two texts agree. `tools/random/Fips203.py` computes the inner functions from the mathematics in the text.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); CCTV ML-KEM (CC0-1.0).
