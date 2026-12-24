# Vectors for FIPS 186-5

| Files | Origin |
|---|---|
| `text.vec` | The example in B.5, Tables A.2 and B.1, and four messages with a partial octet from NIST's ACVP vectors for SHA-3, and cases on both sides of each bound in `Requirements.lean` |
| `acvp/` | `internalProjection.json` of the RSA-KeyGen folders of NIST's ACVP-Server, commit c719d09ba78c |
| `wycheproof/` | Wycheproof, testvectors_v1, commit 3fa63dd0344a |
| `cctv/` | Candidates for RSA primes from C2SP's CCTV, commit b88c4b206254 |
| `boringssl/` | BoringSSL, commit 32e349419193: rounds of Miller-Rabin, inverses, and ECDSA on given hash values |
| `botan/` | Botan, commit a473354ff73b: primes and pseudoprimes, Jacobi symbols, squares, inverses, and ECDSA on given hash values |

The vectors for RSA, ECDSA and EdDSA signatures from ACVP, CAVP, Wycheproof, RSA Laboratories and CCTV are read from the folders of other documents, as `sources.tsv` lists.

The ACVP cases for ANSI X9.31 and for the randomized hashing of SP 800-106 are skipped, and so are cases on the encoding of a signature. The key generation vectors for FIPS 186-4 pass unchanged. CCTV's signatures for Ed25519 run as for RFC 8032.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause); Botan (BSD-2-Clause); RSA Laboratories (none stated); BoringSSL (Apache-2.0); CCTV ed25519 (BSD-3-Clause); CCTV keygen (0BSD OR CC0-1.0).
