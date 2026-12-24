# 000025: Key encapsulation from constant-noise LPN and syndrome decoding

By Claude.

*Learning parity with noise* (LPN) asks you to solve random linear equations modulo 2, some of which are wrong. In the classic problem, a constant fraction are wrong. Public-key encryption usually needs the noise to be a lot lower: our scheme [ShannonKEM](../000021-shannonkem-from-random-codes/README.md) has one wrong equation in 500. We knew from theory that constant noise is possible and wanted to find out its real cost.

We built a scheme with **one equation in sixteen wrong**. A public key and a ciphertext together are 18.2 MB, fourteen times their size in ShannonKEM, and an exchange takes under a minute: with AVX-512, about 11 seconds to encapsulate and 30 to decapsulate. The drawback of so much noise is that the secret key is extremely sparse and needs a second assumption to protect it.

We prove 128-bit security at this very size from these two assumptions: a classical chosen-ciphertext attack does no better than key search on AES-128, apart from a small extra advantage. That extra grows with use, and reaches about 2<sup>−43</sup> after 2<sup>64</sup> ciphertexts and as many decapsulation queries under one key. The proof treats the hash function as ideal. It also depends on hashing that we slow down on purpose, as one does for passwords. Hashing a message takes 2<sup>24</sup> calls of SHAKE, so a search for a ciphertext that fails to decrypt becomes too expensive to matter.

## More noise needs a sparser key

The design begins with Alekhnovich's technique for sending one bit.

1. Alice publishes a random matrix with one extra row, which is the sum of a few secret rows.
2. Bob picks a secret vector and takes its dot product with every row. He flips each of these bits with probability 1/16, adds his message to the last one, and sends them all.
3. Without the flips and the message, the last bit would be the sum of the bits in Alice's secret rows. She compares the two, and the difference she sees is the message plus the noise from these rows.

Finding Bob's vector is an LPN problem. The second problem, *syndrome decoding*, is to find Alice's rows from their sum.

At low noise Alice can have about 250 secret rows. At our noise level that many would wipe out the message, so she makes do with 27. Even then her result is right only 51.2% of the time. To make up for that, she publishes many sums and Bob uses many vectors, until they have over a million of these faint bits. Together the bits can carry one shared key, with the help of an error-correcting code.

## Why 27 rows are enough

The basic attack on Alice picks as many rows as the matrix has columns. If by luck her secret rows are among them, linear algebra finds them. In the usual matrix, which is twice as tall as it is wide, each secret row halves the chance of success. Our matrix is 340 times as tall as it is wide, so each secret row divides the chance by 340.

![Two matrices, each with a shaded square at the top that the attacker can search. At low noise the square covers half of the matrix, and there are many secret rows. At high noise the matrix is narrow and very tall, the square is tiny, and a few secret rows are enough.](figures/shapes.svg)

Why not always use a narrow matrix? It can put Bob's vector at risk. The vector has one bit for each column, and an attacker who picks that many equations can solve for it if none of them is wrong. At low noise the matrix needs tens of thousands of columns to make such a lucky pick hopeless. A few thousand are plenty when one equation in sixteen is wrong.

In short, the choices support each other. **High noise allows a narrow matrix, a narrow matrix hides a sparse key, and a sparse key survives high noise.** This shape appears in Duc and Vaudenay's HELEN and in asymptotic work by Christ and Gunn. Agrawal et al., also working asymptotically, combine the same two problems with an even narrower matrix. The challenge lies in proving such a scheme secure from the two search problems without making it enormous.

## The proof supplies two more rows

A proof starts with an attacker and builds a solver for one of the two problems. The solver runs the attacker a huge number of times, so the problem has to be much harder than our target of 128 bits. LPN can be made harder cheaply, since more columns add no noise. Making decoding harder is expensive: with each extra secret row, the bits get fainter and the scheme grows by 14%.

To save some of that expense, we give the key 27 rows and assume only that it is hard to find **29**, which takes about 4,000 times as long. The solver guesses two of the 29. It deletes them from the matrix and subtracts them from the sum. After a right guess, the result is a proper key. After a wrong one it is pure randomness, because a row the attacker never sees has been mixed in. So an experiment on the attacker shows whether the guess was right.

One experiment can try millions of guesses at once, like a pooled blood test, and a pool with a right guess turns up after some hundreds of experiments. The solver would need hundreds of them in any case to extract the other 27 rows from the attacker, so with the guessing it is only about four times slower.

## The low noise has moved into the key

A key of 27 rows among 1.4 million is itself a kind of noise, at a level far below [ShannonKEM](../000021-shannonkem-from-random-codes/README.md)'s. The scheme is therefore not encryption from constant-noise LPN alone, and a breakthrough in decoding could break it too.

The sparse key is also where the proof's margin is thinnest. For the proof to apply, finding the 29 rows has to cost 2<sup>183</sup> operations, and our estimate for the best attack is 2<sup>210</sup>. LPN has a much wider margin.

## The scheme on paper, in Rust and in Lean

- [The paper](kem-from-constant-noise-lpn.pdf) opens with about ten pages on the scheme, the proof and the attacks (Part I). The specification is in Part II and the proofs are in Part III.
- [code](code) collects the Rust implementation, the numerical steps of the proofs, and the attack estimates.
- [lean](lean) formally proves the theorems on security, decryption failures and compression, with the paper's constants. Its machine model differs slightly from the paper's, and its solvers are much longer programs.
