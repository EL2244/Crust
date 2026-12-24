# Vectors for FIPS 204

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP vectors for ML-DSA, from ACVP-Server at commit c719d09ba78c |
| `wycheproof/` | Wycheproof at commit 3fa63dd0344a. Six cases expect a signer to refuse a key with s₁ or s₂ out of range, which the standard does not ask for, and are left out. |
| `kat/` | Known answers for deterministic ML-DSA, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `boringssl/` | The files in `crypto/mldsa` of BoringSSL, commit 32e349419193: keys and signatures from other runs of ACVP |
| `cctv/` | The accumulated vectors in `ML-DSA/accumulated/README.md` of C2SP's CCTV, commit b88c4b206254, not sampled here: one digest for 100 or 10,000 keys and signatures, and one for the functions of 7.4 on every element of ℤ_q. `accumulated-10000.vec` takes over an hour of processor time and is in no set of `sources.tsv` |
| `text.vec` | The values in the standard |

No published vector signs a message that ends within a byte.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); BoringSSL (Apache-2.0).
