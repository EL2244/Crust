# Vectors for the second text of RFC 8391

The RFC has no test vectors.

| Files | Origin |
|---|---|
| `edges.vec` | The examples of 2.6, Tables 1 and 6, and the ends of each domain |
| `rfc9802.vec` | The self-signed certificates in Appendices B and C of RFC 9802 |
| `registry.vec` | `Xmss.java registry` with Bouncy Castle 1.87 |
| `small.vec` | `Xmss.java sign 1 2 0 3 2 2 0 2 3 2 0 4 4 2 0 1 1 4 2 7 3 6 3 38` |
| `large.vec` | The lines of `Xmss.java sign 1 10 0 700 2 10 0 3 3 10 0 1024 4 10 0 513 1 20 4 1100 1 20 2 2 4 40 8 33 2 60 12 5 3 60 6 1` that verify or use SHA-256 |
| `judged.vec` | `tools/random/Rfc8391Second.py candidates`, one signature for each parameter set, judged by `Xmss.java judge` |
| `../Rfc8391/` | The verdicts in the files of Botan and liboqs |

Keys are not generated for trees of height 16 or 20, where only verification runs.

Of `judged.vec` and `large.vec`, a random part of the program's output is kept.

Terms of the sources: the documents cited (their own terms).
