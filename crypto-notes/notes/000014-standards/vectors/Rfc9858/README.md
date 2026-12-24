# Vectors for RFC 9858

| Files | Origin |
|---|---|
| `text.vec`, `text-long.vec`, `text-tall.vec` | Appendix A: verification, and what the private keys give |
| `acvp/` | NIST's ACVP-Server, commit c719d09ba78c |
| `java-short.vec`, `java-long.vec` | Bouncy Castle 1.87 through `../Rfc8554/java/Vectors.java` |
| `limits.vec` | The example of 2.1 and the registries |

Whole trees are built up to height 10. Of the tree of height 20 in A.4, subtrees of up to 2^11 leaves are built.

Of `java-long.vec`, a random part of the program's output is kept.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST).
