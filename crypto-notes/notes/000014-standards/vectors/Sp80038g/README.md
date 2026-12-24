# Vectors for SP 800-38G

| Files | Origin |
|---|---|
| `text.vec` | The examples in the standard, and the limits of its requirements |
| `nist.vec` | NIST's nine examples for FF1, as redistributed by the Rust crate fpe 0.6.1, and NIST's fifteen examples for FF3, as the tests of mysto/python-fpe give them at commit c51da06c72ca |
| `acvp/` | NIST's ACVP vectors for FF1, from ACVP-Server at commit c719d09ba78c |
| `wycheproof/` | Wycheproof's vectors for FF1 on lists of numerals, at commit 3fa63dd0344a |
| `edges.vec` | Cases from the two sets above: the longest message, the shortest messages and radix 2^16 |
| `bouncycastle.vec` | FF1 and FF3 on random inputs by Bouncy Castle 1.87, a part of the output of `tools/random/Sp80038g.py 1 55` |

Bouncy Castle refuses inputs with fewer than a million possible values, and no outside source has such inputs for FF3.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Wycheproof ([Apache-2.0](../LICENSE.wycheproof)); NIST's examples (NIST); fpe (MIT OR Apache-2.0); python-fpe (Apache-2.0).
