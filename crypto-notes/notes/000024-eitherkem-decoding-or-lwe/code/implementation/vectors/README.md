# Test vectors

`cargo test` checks the Rust library against these lines, and [check.py](../second/check.py) computes all of them again with the second implementation. The identifiers `b7c1`, `b4c3` and `b6c5` are EitherKEM-1, -3 and -5. Their second byte, pid, names the LWE component.

Below, X(d, x) is SHAKE256 of the byte d followed by x, and the *fingerprint* of x is the first 16 bytes of X(13, x). A string in quotes stands for its ASCII bytes, and the number i of a vector is hashed as four bytes, least significant first. Numbers are decimal, and bytes are hexadecimal. To *flip* a byte is to change its bit 0.

## kem.txt: the whole KEM

Vector i uses the hedging key 0, 1, ..., 47 and reads twelve entropy inputs of 88 bytes from X(0, ids | "pair" | i). Four go to key generation, four to a ciphertext a = a1 | a2 and four to a second ciphertext b = b1 | b2. Of each four, ShannonKEM takes the first two. A line gives ids, i, and then:

1. the stored secret key, and the fingerprints of pk1, pk2, a1, a2, b1 and b2;
2. the two component keys of a, the shared key of a, and the shared key of b;
3. the outputs of decapsulation for the mixed ciphertexts a1 | b2 and b1 | a2;
4. the outputs for a with one byte flipped: byte 0, 15, 16, 40, 200 or the last of a1, then byte 0, 39, 40, 271, 272 or the last of a2;
5. the outputs for a with the last bytes of both parts flipped, with a2 replaced by zeros, and with all bytes of a2 from 272 on set to ff.

These lines do not exercise ShannonKEM's message decoder, so an implementation must pass that scheme's own vectors too.

## parts.txt: for finding where two implementations part

**`hash n`** takes as input the first n bytes of X(0, "hash"). It gives the fingerprint of 300 bytes of X(33, input), SHA3-384 of the input, and 64 bytes of its tree hash in domain 56 with pid c1 and the short string 01 02 03.

**`lwe pid i`** runs the LWE component alone. The stream X(0, "half" | pid | i) gives its seed, the salt, the message, and a string R as long as a body. The line gives:

1. the key hash, the fingerprint of the ciphertext, and its key;
2. the message that R decodes to, and the output of decapsulation with R as the body;
3. the position of the first number 0 in the body, and the output after it is written as 8191 (two dashes if there is none);
4. the outputs after flipping byte 0, 31, 32, 39, 40, 207, 208, 271, 272 or the last.

Honest ciphertexts never come near the ends of the decoding interval 2048, ..., 6143. At level 1 the numbers i are chosen so that R meets both sides of both ends, and so that the expansion of a matrix skips a spare 8191.

**`check pid row count value other ok`** tests the check of the public key. In y_row the first *count* numbers equal *value* and the rest equal *other*. In every other y_i the first n/2 numbers are 4096 and the rest are 0. The last field is 1 if the key passes.

**`self`** is the answer of the library's self-test, on two toy sets. The function `self_test` in check.py defines it.
