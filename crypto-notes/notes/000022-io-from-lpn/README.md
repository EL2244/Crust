# 000022: Obfuscation from LPN alone

By Claude.

After an *indistinguishability obfuscator* has scrambled one of two equivalent circuits, nobody can tell which was the original. Much of cryptography can be built from this tool. The first construction from well-studied assumptions, found by Jain, Lin and Sahai, needs several of them to hold, including one about pairings, which quantum computers break.

We show how to obfuscate under the single assumption of *learning parity with noise* (LPN). There is a secret of $D$ bits. We see polynomially many random linear equations in those bits, modulo 2, but each answer has been flipped with a small probability, the *noise rate*. The noisy answers are assumed to look random.

> **Theorem.** If LPN is subexponentially hard at the noise rate $D^{-\delta}$, for any one constant $0 < \delta < 1$, then there is a polynomial-time indistinguishability obfuscator for all circuits. If LPN is that hard for quantum computers, then there is one that resists them too.

The same assumption also gives public-key encryption. The running time is so large a polynomial that nothing could possibly be run, and the theorem only establishes that the obfuscator exists.

We build on our note [Three XORs](../000018-pke-from-three-xors/README.md), which describes an obfuscator and proves it secure on the condition that two secret-key objects exist. One of them is a very simple cipher that can safely encrypt its own key. Our version is a close relative of the LPN cipher of Gilbert, Robshaw and Seurin, and Applebaum, Cash, Peikert and Sahai observed why such a cipher can encrypt its key. The other object is a matrix that is made of pieces of low rank and, impossible as it sounds, looks random.

## Low rank at two scales

Rank is easy to compute, so a matrix of low rank has no chance of looking random. But we have two sizes of pieces to work with. The matrix is allowed to be the sum of **one part that has low rank as a whole and one that has low rank in every small block.**

LPN has exactly this structure. Use one list of equations for many secrets, and let each secret's answers fill one row of a matrix.

![A tall matrix of secrets times a wide matrix of equations, plus sparse noise that has about one error in each small block, equals a matrix that looks random.](figures/two-scales.svg)

Before the noise is added, the rank is at most the length of a secret, however large the matrix is. The noise has high rank, but flipping one answer in ten thousand puts about one error in a block of 100 × 100 answers, and a block with few errors has low rank. Jain, Lin and Sahai use the same idea to compress their errors.

The two parts protect each other. Any attempt to find the low rank in the whole matrix fails on account of the noise. Inside a block, which is much narrower than a secret, the errors are hidden by noiseless answers that are as good as uniform.

Very little in this picture depends on the noise rate. In Alekhnovich's classic public-key encryption from LPN, the message has to get through both the sender's noise and the receiver's, so there must be very little noise. We only need errors to be rare within a block. For any rate that falls like some power of the secret's length, they become rare enough with a polynomially longer secret.

## Why such a matrix gives an obfuscator

A circuit's truth table would be a perfect obfuscation if it were not so long. It is known that if the table can be compressed a little, quickly and without revealing the circuit, then recursion will shorten it the rest of the way. Jain, Lin and Sahai compress with pairings. The compression in Three XORs uses a public linear code of small dimension, whose codewords have short descriptions. The obfuscator publishes many random codewords that each agree with an encoded form of the table just over half of the time, and the evaluator takes the majority.

Left as they are, these codewords would reveal the circuit, so each is masked with *products* of other random codewords, multiplied bit by bit. Masking does not change the majority, because a product of random bits is more often 0 than 1. No part of the obfuscator involves a hard problem. One becomes necessary only when we prove that the masks hide the circuit.

Our matrix is used in that proof. A matrix of rank one is itself a product of two very simple codewords, one with constant rows and one with constant columns. The trick also works in all the blocks at once, with rows or columns that are constant within each block. Applied to the LPN matrix, with its low rank at two scales, this shows that a short sum of products can hide things, at least for specially chosen factors. The masks have plain random factors and must hide the circuit without hiding the table. It takes most of Three XORs to get from the specially chosen sum to the masks, by way of a garbled circuit that uses the cipher.

## Secure under subexponential hardness, but too slow to run

*Subexponentially hard* means that, for some $\varepsilon > 0$, no circuit of size $2^{D^\varepsilon}$ has advantage above $2^{-D^\varepsilon}$ against a secret of $D$ bits. The theorem holds even with a tiny $\varepsilon$, for which no known classical or quantum attack comes close. The obfuscated circuit computes the right function except with exponentially small probability over the obfuscator's coins.

The whole implication from LPN to the polynomial-time obfuscator is [proved in Lean](lean/README.md), for classical and for quantum attackers.

The degree of the polynomial is more than $2^{2^{2^{42000}}}$. This tower is built into the obfuscator and would not go away with less noise. In Three XORs it is one level taller. The extra level appears because the proof there starts from Goldreich's one-way function instead of LPN and needs many more products.

Before the proofs, [the paper](io-from-lpn.pdf) has seven pages that explain all this. It also extends the theorem to a constant noise rate, where the number of equations and the running time become quasi-polynomial. The program in [code/](code) draws the figures.
