# Vectors for the second text of RFC 9858

| Files | Origin |
|---|---|
| `rfc-*.vec` | The four test cases of Appendix A, by `tools/rfc8554-second.py` |
| `text.vec` | The example and tables in the text, by `tools/rfc8554-second-edges.py` |
| `../Rfc9858/acvp/` | The ACVP vectors of the first text, by `tools/convert/Rfc9858Second.py` |
| `bouncycastle.vec` | All 16 LM-OTS parameter sets and HSS with 2, 3 and 8 levels, by `outside/Lms.java` with Bouncy Castle 1.87 |

The tree of A.4 has height 20. Its signature is verified and its one-time signature made again, but its public key is not.

Terms of the sources: the documents cited (their own terms).
