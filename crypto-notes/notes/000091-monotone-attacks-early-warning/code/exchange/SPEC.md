# Specification of the key exchange

This file fixes the bytes of the key exchange in [the paper](../../monotone-attacks-early-warning.pdf). The exchange is meant for passive attackers: each key pair is used once, over an authenticated channel. The **recipient** makes the key pair and the **sender** encapsulates.

## 1 Parameters and encoding

Vectors are taken modulo the prime q = 65521. The public matrix A is k × k. Each party has J error vectors, each a sum of t errors. The secret polynomial has K coefficients modulo the prime M.

| Set | k | t | J | M | K | Public key, bytes | Ciphertext, bytes |
|---|---|---|---|---|---|---|---|
| fixed-128 | 32,768 | 384 | 15 | 757 | 16 | 983,072 | 983,554 |
| fixed-toy | 1,024 | 68 | 15 | 757 | 16 | 30,752 | 31,234 |

The set of the paper is fixed-128; fixed-toy is insecure and exists for tests.

A public key has 2Jk + 32 bytes and a ciphertext has 2Jk + 2J² + 64 bytes. An input of the wrong length gives an error.

Indices start at 0, and ‖ joins byte strings. u16, u32 and u64 write an integer in 2, 4 and 8 bytes, least significant first. Unless stated otherwise a number is written as its u16, and a vector as its coordinates in order. Numbers mod q lie in 0..q−1, and numbers mod M in 0..M−1. When a public key or ciphertext is read, each number in it is reduced mod q. Seeds and tags are plain bytes. Hashes and comparisons use the bytes as received.

## 2 Hashing and the matrix

Every hash input starts with a 24-byte prefix, made of eight ASCII characters, a label and the parameters:

    prefix(label) = "exchange" ‖ u16(label) ‖ u16(0) ‖ u32(k) ‖ u16(t) ‖ u16(J) ‖ u16(M) ‖ u16(K)

The labels are: 1 matrix, 2 recipient's secrets, 3 public key, 4 sender's secrets, 5 transcript, 6 tag and shared key.

H(label, data) is the output stream of SHAKE256(prefix(label) ‖ data). It is read from the start, and no byte is read twice.

**The matrix** comes from a 32-byte seed. Let B(row, block, counter) be the first 168 bytes of

    SHAKE128(prefix(1) ‖ seed ‖ u64(row) ‖ u64(block) ‖ u64(counter)),

read as 84 u16 values. Then A[row, col] is value number (col mod 84) of B(row, ⌊col/84⌋, counter), for the least counter ≥ 0 at which that one value is below q. Values past column k − 1 are unused.

## 3 Sampling

**Draw(R)** reads the next 48 bytes of a stream as an integer U, least significant byte first, and returns ⌊R·U / 2^384⌋, which lies in 0..R−1.

**ErrorVector()** starts with the zero vector of length 2k and adds t errors. An error is a position and a value: read position = Draw(2k), then value = Draw(q), and add the value at that position mod q. Positions may repeat and values may be zero. The result is returned as a pair: the first k coordinates and the last k.

**Polynomial()** reads p_0, …, p_(K−1), in that order, each by Draw(M). Then P(x) = (p_0 + p_1·x + … + p_(K−1)·x^(K−1)) mod M. In a hash input, P stands for this list of K coefficients.

## 4 Key generation

Key generation takes 96 random bytes: seed (32), then σ (64).

1. From H(2, seed ‖ σ), read (s_i, s′_i) = ErrorVector() for i = 0..J−1.
2. Compute the syndromes b_i = A·s_i + s′_i mod q.
3. The public key is pk = seed ‖ b_0 ‖ … ‖ b_(J−1). The recipient keeps pk and either σ or the s_i, in any format.

Below, h is the first 64 bytes of H(3, pk).

## 5 Encapsulation

Encapsulation takes pk and 64 random bytes ρ. The ciphertext holds a J × J table, whose entry (i, j) pairs the recipient's error vector i with the sender's error vector j.

1. From H(4, h ‖ ρ), read P = Polynomial(), and then (w_j, w′_j) = ErrorVector() for j = 0..J−1.
2. Compute the syndromes c_j = Aᵀ·w_j + w′_j mod q.
3. Compute the entries of the table, y_ij = (⟨w_j, b_i⟩ + P(iJ + j)) mod q.
4. Let ct_0 be c_0 ‖ … ‖ c_(J−1), followed by the y_ij in increasing order of iJ + j. Let T be the first 64 bytes of H(5, h ‖ ct_0).
5. From H(6, T ‖ P), read the tag (64 bytes) and then the shared key (32 bytes).
6. The ciphertext is ct_0 ‖ tag.

## 6 Decapsulation

1. Split the ciphertext and compute T. For each entry of the table, compute z_ij = (y_ij − ⟨s_i, c_j⟩) mod q.
2. Erase the entries with z_ij ≥ M, and let N entries remain. Look for a polynomial P′ with K coefficients mod M such that P′(iJ + j) ≠ z_ij for at most (N − K)/2 of them. There is at most one, and none if N < K. The Berlekamp–Welch decoder finds it; the bound must be checked on the decoder's output.
3. If P′ exists and H(6, T ‖ P′) starts with the tag, return the next 32 bytes of that stream. Otherwise decapsulation fails.

Call an entry correct if z_ij = P(iJ + j). Unless another polynomial gives the same tag, decapsulation of an honest ciphertext succeeds exactly when

    (correct entries) − (incorrect entries that are not erased) ≥ K.

## 7 The key exchange

An **attempt** is three messages over an authenticated channel: the public key, the ciphertext, and one byte from the recipient (1 for success, 0 for failure). Any other value of that byte is an error. The sender uses the shared key only after a 1. After a 0, both parties start again with fresh random bytes, including a fresh seed. They give up after 100 attempts. Reusing a key pair is unsafe.

**Deleting secrets.** The sender deletes every secret but the shared key before sending the ciphertext, and deletes that key after a 0. The recipient deletes the secret key before sending the byte.

**Timing.** The time taken to make each message must not depend on secrets; it may depend on the public matrix. The recipient should pass all J² entries through the decoder, masking the erased ones, and should compute and compare the tag even if decoding failed. The sender must hide which rows of A it reads, how many, and how many of their values need a counter above 0.

## 8 Known answers

For a set and a test number, take the first 224 bytes of SHAKE256 of the ASCII text "name number", such as "fixed-128 0", with no newline. No hash in this section has a prefix. Key generation uses the first 96 bytes and encapsulation the last 64; the 64 between them are not used.

A line of KAT.txt gives the name, the number, and then in hexadecimal the first 16 bytes of SHAKE256(pk), the same for the ciphertext, and the sender's shared key. It ends with "agreed" if decapsulation succeeds and "restart" if it fails. There are two lines for fixed-128 and five for fixed-toy.

Intermediate values, for debugging:

| Test | Start of row 0 of A | Recipient's first error |
|---|---|---|
| fixed-toy 0 | 30043, 25773, 63635, 22786 | position 895, value 9974 |
| fixed-128 0 | 49025, 47611, 38052, 5065 | position 54176, value 19018 |
