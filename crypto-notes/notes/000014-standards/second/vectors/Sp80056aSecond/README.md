# Vectors for the second text of SP 800-56A

| Files | Origin |
|---|---|
| `text.vec` | Tables 1 and 24 to 26, the example of truncation, and where keys, nonces and confirmation occur, written from the text |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c |
| `cavp/` | NIST's CAVP files and the examples of RFC 5114, from cryptography_vectors 50.0.2 |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a |

NIST's vectors cover all seven ECC schemes and four of the FFC schemes (dhHybrid1, dhEphem, MQV1, dhStatic). The other three, the refusals of the primitives, key generation from given bits and the formats of FixedInfo have random vectors only.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
