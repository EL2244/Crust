# Vectors for SP 800-208

The publication has no test vectors. The keys and signatures in this folder are computed from the prose of the text by `tools/random/Sp800208.py`, and `make/` compares the verdicts for n = 32 with those of Bouncy Castle 1.87.

| Files | Origin |
|---|---|
| `text.vec` | The tables, requirements and failures, written from the text |
| `small.vec` | Low trees, and the operations of the external device with and without skipped indices |
| `sets.vec` | For each of the 44 parameter sets of section 5 a signature and a damaged one, on trees whose nodes off the path are random |
| `keys.vec` | Keys and signatures for trees of height 3, 5 and, with SHA-256, 10 |
| `../Rfc8554/`, `../Rfc9858/` | The key pairs, HSS signatures and verdicts there, and NIST's ACVP files for LMS |
| `../Rfc8391/` | The verdicts there, where sets that section 5 does not approve are refused |
| `../Rfc8391/botan/`, `../Rfc8391/liboqs/` | The cases of Botan and liboqs with approved sets: all twelve of XMSS, with key pairs for height 10, and the eight of XMSS^MT with SHA-256 and n = 32, with the top and bottom trees up to height 10 |

For XMSS^MT with n = 24 or SHAKE256, and for the external device, the vectors rest on the text alone.

Of `keys.vec` and `sets.vec`, a random part of the program's output is kept.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); Botan (BSD-2-Clause); liboqs (MIT).
