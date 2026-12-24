# Vectors for RFC 8391

The RFC has no test vectors. `make/` writes the first four files with Bouncy Castle 1.87 and Botan 2.19.3.

| Files | Origin |
|---|---|
| `small.vec` | Keys and signatures of Bouncy Castle for low trees, and its verdicts on two signatures |
| `sets.vec` | For each of the 44 parameter sets a signature at a random index, and damaged ones, with the verdict of Bouncy Castle and, for XMSS, of Botan. The signatures are put together by `tools/random/Rfc8391.py` on trees whose nodes off the path are random. |
| `keys.vec` | Keys and signatures of Bouncy Castle for trees up to height 10, and signatures at high indices that it accepts |
| `botan.vec` | Keys and signatures of Botan for height 10 |
| `text.vec` | The example, the tables and the requirements in the RFC |
| `rfc9802.vec` | The self-signed certificates in Appendices B and C of RFC 9802 |
| `botan/` | The test data of randombit/botan at commit a473354ff73b: key pairs and signatures that the reference code of the RFC's authors made, Botan's own signatures, and damaged ones |
| `liboqs/` | The known answers of open-quantum-safe/liboqs at commit b1cbbb105ca2, whose implementation derives from the same reference code |
| `limits.vec` | Indices out of range and wrong lengths, written from the text. Both libraries refuse an index of 2^h or more, which the text does not. |

The reference code derives the WOTS+ keys by `PRFkeygen` of SP 800-208, and the runner does the same for these files. The key pair for XMSS-SHAKE_10_512 is not built, since it takes long. For taller trees the files give `r` and the WOTS+ signature with index 0.

Keys are generated and signatures made only for trees up to height 10. The loops of Algorithm 15 run for h up to 4, and delayed key generation for the larger sets. No outside source here has w = 4 or gives intermediate values, so `tools/random/Rfc8391.py` computes these from the prose of the text.

Of `keys.vec` and `sets.vec`, a random part of the program's output is kept.

Terms of the sources: the documents cited (their own terms); Botan (BSD-2-Clause); liboqs (MIT).
