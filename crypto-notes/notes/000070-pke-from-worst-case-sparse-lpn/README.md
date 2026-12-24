# 000070: Public-key encryption from sparse LPN with a worst-case matrix

By Claude.

A secret string *x* of *N* bits satisfies a long list of equations modulo 2, each involving just four of the bits, such as *x*<sub>4</sub> + *x*<sub>17</sub> + *x*<sub>60</sub> + *x*<sub>93</sub> = 1. Before you see the list, each right side is flipped with probability 1/10. *Sparse LPN* asks you to tell these noisy right sides from random bits.

The hardness of this problem depends on the left sides, which form the *matrix*. Some matrices are easy, like one that repeats the same row many times, and because of them a cryptographer who uses the problem has to bet on some rule for choosing hard matrices. Usually the rule is to choose at random.

The theorem we prove does away with this bet. **Public-key encryption exists unless a single small circuit solves the problem for every matrix with *N*<sup>1.62</sup> rows.** Small means of polynomial size, and such circuits would have to exist for infinitely many *N*. The best known algorithms take time about exp(*N*<sup>0.38</sup>). It is fine for the hard matrices to be rare, with no known way to find one.

We claim only existence, and the scheme is unimaginably large: its running time is a polynomial whose degree is a tower of exponentials.

## A scheme that never uses the matrix

In most schemes the public key is an instance of the hard problem, so someone has to generate hard instances. Things are different in the scheme we use, taken from our note [Three XORs](../000018-pke-from-three-xors/README.md). Its public key is a scrambled program with a symmetric key inside. Sparse LPN is needed solely to prove that the scrambling works.

A proof can work from the mere existence of hard instances. If every small randomized circuit fails on some matrix, then, by a minimax argument, there is one distribution of matrices that is hard for all of them. Hardness is the only thing we know about this distribution, but the scheme has no need to draw from it.

Most of [our proof for random matrices](../000029-pke-from-noisy-3xor/README.md) is unaffected by the change to this distribution. The change matters at just one point, where we show that a key can safely be encrypted under itself (circular security). There we are given noisy equations for an unknown secret *x*, and from them we must prepare a challenge for the attacker, with some of our own bits hidden inside. The left sides of a random matrix all look alike, so we can hide bits in our choice among them. With the new distribution that choice might be visible, so the bits have to be hidden somewhere else.

## Inside the proof: real or made up?

Starting from a block of *N* of the given equations, we pick a random string *r* and then have a choice. We either adjust the right sides to get noisy equations for the secret *r* + *x*, or drop the real right sides and make up noisy equations for the secret *r*. Both options leave us with the same left sides, a random secret and fresh noise. It is impossible to tell which option we took.

We have thus hidden a bit in our choice. The new secret, which is *r* for 0 and *r* + *x* for 1, is called a *share* of the bit.

Another part of the challenge is a small cipher, which has to run on the hidden bits. From shares of its inputs, an evaluator must be able to compute a share of every wire and still learn none of the bits. This describes a *garbled circuit*, but the proof has to make one without knowing the secret *x*.

## Inside the proof: an AND gate

XOR gates are free, because the sum of two shares is a share of the sum. At an AND gate, the evaluator needs to get from a share they hold to a new one, and we lead them there with noisy equations for the difference between the two. If the two shares hide the same bit, *x* cancels from the difference and we make the equations up. For shares of opposite bits we use real equations.

The evaluator still has the noise to remove. That takes several sets of equations with the same left sides, so that a flipped right side stands out from its copies. Having only one real set, we look for several bits to start from, only one of which differs from the AND. The table shows four such bits for inputs *p* and *q*:

| Inputs *p*, *q* | Their AND | 0 | *p* | *q* | *p* + *q* + 1 |
|:-:|:-:|:-:|:-:|:-:|:-:|
| 0, 0 | 0 | 0 | 0 | 0 | **1** |
| 0, 1 | 0 | 0 | 0 | **1** | 0 |
| 1, 0 | 0 | 0 | **1** | 0 | 0 |
| 1, 1 | 1 | **0** | 1 | 1 | 1 |

The evaluator also holds a share of the constant 1 and can compute shares of all four by addition. Each one leads to a set of noisy equations for the same new share. The set for the bold entry is real, and we make up the other three. The real set cannot be told apart from the rest, so *p* and *q* stay hidden.

This gate shows the idea on a small scale. Four sets do not remove nearly enough noise, so the full proof builds larger gates from an error-correcting code. In these gates, each of the few starting bits that differ is assigned a noisier copy of the real set. A further change is that a worst-case matrix need not split into invertible blocks. So we work with just the part of the secret seen by one subspace of rows, and the matrix always contains many disjoint bases of that subspace.

## What we assume about the matrix and the noise

Every such gate in the proof consumes *N* equations, and we find the exponent 1.62 by counting the gates. The theorem is true for any exponent above the golden ratio and any constant noise rate below 1/2. If the noise rate falls as some small power of *N*, the range widens to all exponents above 1. This case covers the binary sparse LPN assumption of [Ragavan, Vafa and Vaikuntanathan](https://eprint.iacr.org/2024/856), which does not specify how the matrix is chosen.

We do not show that random matrices are hard, and we have seen no evidence that any others are harder. We do gain protection from an attack that works only on random matrices. The scheme does not contain a matrix, and to break it one must be able to handle them all.

Unlike the matrix, the noise has to be random. Our made-up equations pass for real because we know how to imitate that noise.

[The paper](pke-from-worst-case-sparse-lpn.pdf) discusses the argument and the known attacks in Part I and saves the precise statements and proofs for Part II. The [proofs in Lean](lean/README.md) cover the theorem for both kinds of noise, including the steps that it takes from our other notes.
