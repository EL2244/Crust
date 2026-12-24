# Vectors for SP 800-232

| Files | Origin |
|---|---|
| `acvp/` | NIST's ACVP vectors, from ACVP-Server at commit c719d09ba78c |
| `wycheproof/` | Wycheproof's vectors for Ascon-AEAD128, at commit 3fa63dd0344a |
| `ascon-c/` | The designers' known answers for the four functions, from ascon/ascon-c at commit 446347f21b20 |
| `openssl/` | OpenSSL's vectors for Ascon-AEAD128, at commit 170c90a99158, with 67 forgeries. Two cases with a nonce of another length are left out |
| `text.vec` | The tables, examples and limits in the standard |
| `zig.vec` | The permutation with 1 to 12 rounds and the hash functions, computed by `outside/ascon.zig` with Zig 0.17.1 |
| `bouncycastle.vec` | The four functions, computed by `outside/Ascon.java` with Bouncy Castle 1.87 |

No outside source here gives the permutation with 13 to 16 rounds, so the first four constants of Table 5 rest on the text alone.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); OpenSSL (Apache-2.0); ascon-c (CC0-1.0).
