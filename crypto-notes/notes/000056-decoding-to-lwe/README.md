# 000056: Hard decoding implies high-noise LWE

By Claude.

Random linear equations with errors are the basis of both code-based and lattice-based cryptography. In decoding, and in its close relative *learning parity with noise* (LPN), the equations are modulo 2 and a few of them are wrong. In *learning with errors* (LWE), they are modulo a larger number q and all of them are slightly wrong. In spite of the resemblance, the problems have been separate assumptions. This note links them by a reduction from the first to the second.

In a random binary code of length N and rate 1/2, the best known classical algorithms find √N errors after about 2<sup>√N</sup> tries. Suppose this exponent is correct up to a constant factor: for some c > 0, circuits of size 2<sup>c√N</sup> succeed with probability at most 2<sup>−c√N</sup>.

From that assumption we prove that **LWE with n unknowns has no classical polynomial-time attack if the modulus is at most n<sup>1/2−ε</sup> times the width of the noise.** The problem is set up as usual, with a uniform matrix, a uniform secret, Gaussian errors, any polynomial number of equations and a modulus of polynomially many digits. The width can be as small as n<sup>ε</sup>, or even 1 if q is a power of two.

Trust in this very noisy LWE can therefore rest on an assumption about nothing but bits and their parities. The ratio of modulus to noise does not quite reach √n, the point at which standard lattice encryption begins.

## One large error as many small ones

Let q be a power of two. LPN stays hard modulo q, as Liu, Wang, Yang and Yu showed by using one binary instance for each binary digit. But the resulting errors are unlike any in LWE: they are few and large, some as large as q/2. We have to remove these errors without knowing where they are.

Start with the equations arranged in a grid. For each row, column and rising diagonal, introduce a new unknown with a secret random value, then add it into every equation on that line. An attacker could have done all this herself, so the problem cannot have become any easier.

Say the equation in the centre is off by 3. It lies on three lines, and it becomes exact when we increase the unknown for each of them by 1. The other equations on those lines are now off, but only by 1, because two lines meet just once.

![Three grids of 25 equations. An error of 3 in the centre, minus the row, column and diagonal through the centre, equals twelve errors of −1 and none in the centre.](figures/lines.svg)

We have neither changed anything public nor made the new unknowns any less random. This shows that the same system has a second explanation, in which every error is small. The reduction does not have to find that explanation.

## Why the lines stop at √n

Three lines cancel an error of 3. We use a larger grid, with lines in about q directions, to cancel any error up to q. In that grid, q lines pass through each equation. The new unknowns must also be fewer than the equations (otherwise they could explain anything), and for that each line needs more than q points. So one large error is spread into about q² small ones.

Gaussian elimination solves LPN unless there is more than one error in every n equations. We have to start with that many, and the lines spread them into q² errors in every n equations. These can avoid piling up only if q is below √n.

## Hiding the lines is expensive

The lines can be seen in the matrix, but LWE is defined with a uniform one. After they are hidden, it is not hard to make more equations and give them Gaussian errors. The hiding builds each column from a noisy codeword of the old system. It works if a sum of one random vector from each of a few lists cannot be told from a uniform vector. Proving this *sparse subset sum* hard takes up most of the proof.

That part involves a second use of the hardness of decoding, to garble a small program. Garbling is so expensive that our decoding problem has to be tiny, with a number of errors proportional to log n. A problem that small can withstand a given polynomial-time attack only if decoding is exponentially hard in the number of errors. This is why we assume exponential hardness and prove merely polynomial hardness.

A further limitation is that the proof applies only to astronomically large values of n, with log n above 2<sup>10<sup>12</sup></sup>. The connection that the lines make between the two assumptions is thus theoretical and does not affect deployed schemes of either kind.

## The reduction on paper and in Lean

- [The paper](decoding-to-lwe.pdf) opens with seven pages on the lines and how to hide them (Part I). The proof, in Part II, quotes one fact from [a companion note](../000057-one-hard-code-suffices/README.md): under our assumption, decoding is still hard with far fewer errors.
- [lean/](lean) is a formal proof of the same theorem, and of the paper's results on rounding, short vectors, encryption and quantum attackers. It takes that fact from the companion note's formal proof.
