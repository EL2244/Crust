# Vectors for the second text of SP 800-38A

| Files | Origin |
|---|---|
| `edges.vec` | The example of B.1, and the ends of each domain |
| `../Sp80038a/`, `sample/` | The published vectors for CBC, CFB and CTR that the first text runs, and a sample of the large files |

A vector for CTR tests the counter blocks through the sum of its plaintext and ciphertext. One round in ten of the Monte Carlo tests of CFB1 and CFB8 runs as a message of 1000 segments. No published vector has a segment length other than 1, 8 and 128 with AES, a part of a block other than its last bits, or a message nonce. PyCryptodome gives these on whole bytes, and the other random vectors follow the descriptions in words.

Terms of the sources: the documents cited (their own terms); ACVP-Server (NIST); CAVP (NIST); cryptography_vectors (Apache-2.0 OR BSD-3-Clause).
