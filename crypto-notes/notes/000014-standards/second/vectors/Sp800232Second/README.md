# Vectors for the second text of SP 800-232

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP vectors, from ACVP-Server at commit c719d09ba78c |
| `wycheproof/` | Wycheproof's vectors for Ascon-AEAD128, at commit 3fa63dd0344a |
| `../Sp800232/` | The designers' known answers and OpenSSL's vectors |
| `text.vec` | The tables and figures in the text, and the ends of each domain |

No published vector has a permutation with other than 8 or 12 rounds. The random vectors have one for each number of rounds, computed with Python's integers.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); OpenSSL (Apache-2.0); ascon-c (CC0-1.0).
