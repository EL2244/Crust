# Vectors for RFC 8554

| Files | Origin |
|---|---|
| `text.vec`, `text-long.vec`, `text-tall.vec` | Appendix F: verification, and what the private key of test case 2 gives. The limits of 4 and 5.2 |
| `java-short.vec`, `java-long.vec` | Bouncy Castle 1.87 through `java/Vectors.java`, with verdicts on changed HSS signatures that OpenJDK 21 shares |
| `java-mixed.vec` | The same, for parameter sets of RFC 9858, which give pairs with m ≠ n and shorter keys of three levels, with `mixed.` put before each line |
| `botan/` | The test data of randombit/botan at commit a473354ff73b, made with cisco/hash-sigs: public keys, HSS signatures with two and eight levels, and refusals |
| `liboqs/` | The known answers of open-quantum-safe/liboqs at commit b1cbbb105ca2, for heights 5 to 20 |
| `mbedtls/` | The verdicts in the test data of Mbed-TLS/TF-PSA-Crypto at commit 9cf5b1cd131d, on signatures of pyhsslms, hsslms and hash-sigs |
| `limits.vec` | Examples, constants and failures, written from the text |

Whole trees are built up to height 10, and single nodes of trees of height 15. The verdicts on a byte appended to an LM-OTS key or signature are taken from the text.

Of `java-long.vec`, a random part of the program's output is kept.

Terms of the sources: the documents cited (their own terms); Botan (BSD-2-Clause); liboqs (MIT); TF-PSA-Crypto (Apache-2.0 OR GPL-2.0-or-later).
