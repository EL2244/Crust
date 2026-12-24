# Vectors for the second text of FIPS 186-5

| Files | Origin |
|---|---|
| `text.vec` | The tables, the example of B.5 and the ends of each domain, by `tools/fips186-second.py` |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c. For ECDSA key and signature generation, the first test of each group |
| `wycheproof/` | Wycheproof, commit 3fa63dd0344a |
| `../Fips186/`, `../Sp800186/` | Candidates for primes, inverses and squares from CCTV, BoringSSL and Botan |

The server takes the strength 128 for moduli of 4096 bits. No published vector reaches a limit on the number of candidates, a wrap of the seed or a second attempt at `q`. The random vectors do, on small parameters.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../../../vectors/LICENSE.wycheproof)); Botan (BSD-2-Clause); BoringSSL (Apache-2.0); CCTV keygen (0BSD OR CC0-1.0).
