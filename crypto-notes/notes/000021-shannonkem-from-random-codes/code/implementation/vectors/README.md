# Test vectors

The C program in [second](../second/) made these lines, and `cargo test` checks the Rust library against them. The ids `b7`, `b4` and `b6` are ShannonKEM-1, -3 and -5. Another implementation needs only these. The ids `98` to `9c` are toy sets, listed in [parameters.txt](../second/parameters.txt), with which our two programs test each other on rare cases. They have shapes that the paper's specification does not cover, so the C program defines them. For example, their ciphertexts may end inside a byte, which is then completed with hashed *fill bits*.

This builds the C program and prints vector 0 of ShannonKEM-1, which is the first line of `kem.txt`, followed by lines of `parts.txt`. The top of [vectors.c](../second/vectors.c) lists its other commands.

    cd ../second && gcc -O3 -march=native -fopenmp vectors.c -o vectors -lm && ./vectors kat b7

Below, X(d, x) is SHAKE256 of the byte d followed by x, and the *digest* of x is the first 16 bytes of X(13, x). Numbers are decimal, and bytes are hexadecimal.

## kem.txt: the whole KEM

Vector i takes its master seed from X(0, id | i | 0), and its salt and message from X(0, id | i | 1), with i in four bytes, least significant first. A line gives the id, i, the number of rejected candidates, the digests of the decoding table (16 bytes for each entry), of the public key and of the ciphertext, the shared key, and the output of decapsulation after bit 0 of the last byte is flipped.

## parts.txt: for finding where two implementations part

A line starts with its kind and the id. Where it needs a key or a ciphertext, it uses vector 0.

| Kind | Fields |
|-|-|
| `row` | A number i, and the digest of the first ⌈(k + ℓ_A)/8⌉ bytes of row i. The rows from k on are the slot strings. |
| `chain` | The first link, the first share, the last link and the sum of the shares. |
| `tree` | The hash of the public key, and its eight leaves. |
| `sample` | A weight t, a case, a group number, the bytes of that group, its ranks, and the digest of the t positions (four bytes each). The other groups are read from X(0, id \| 3). |
| `point` | The evaluation points at level 2 of the message code. |
| `patterns` | The number of allowed patterns at each level. |
| `flip` | A field of the ciphertext, a bit number counted from the start of the ciphertext, and the output of decapsulation after that bit is flipped. |
| `core` | The digest of the core ciphertext, and the output of decapsulation if it is sent without relabeling. |
| `other` | A number i, and the output of decapsulation if the core ciphertext is relabeled for the key of vector i. |
| `stored` | The stored secret key. |
| `coins` | The master seed, then the salt and message, that come from the hedging key 0, 1, ..., 47 and fixed entropy, and the digest of the tag as it is sent, after relabeling. Draw n is 88 bytes of X(0, 1 \| n \| 0), with four bytes for each number; key generation takes n = 0, 1 and encapsulation n = 2, 3. |

## decoder.txt: the message decoder

Honest ciphertexts are so easy to decode that a faulty decoder passes on all of them, and then fails far more often than the paper proves. These inputs are built to lie at the edge of what the decoder must do: the sent message is just within or just beyond the allowed patterns, or a rival is one behind.

A `decode` or `tie` line gives the id, the level and the case that it tests, the first 80 bytes of the tag, the expected message, the noisy string γ′, and a string M of 16 bytes. Entry n of the decoding table is the mask of slot n plus (U_n AND M), cut to ℓ_A bits, where U_n is bytes 16n to 16n + 15 of X(0, id | 2). The answer to a `decode` line does not depend on the rule for ties; the `tie` lines test that rule.
