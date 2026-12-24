# Vectors for SP 800-38B

| Files | Origin |
|---|---|
| `text.vec` | The examples and constants in the standard, cases at its limits, and the subkeys in RFC 4493 |
| `nist/` | The examples for AES and TDEA in the edition of 2005, as redistributed by the Python package cryptography_vectors 50.0.2 |
| `acvp/` | NIST's ACVP vectors, from ACVP-Server at commit c719d09ba78c |
| `wycheproof/` | Wycheproof's vectors for AES-CMAC, at commit 3fa63dd0344a |

Wycheproof's cases with keys that AES does not take are left out. TDEA enters as a table, as for SP 800-38A.

None of these gives CMAC on messages that end within a byte. The random vectors form the last block in Python and chain the blocks with an outside CBC.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); NIST's examples (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
