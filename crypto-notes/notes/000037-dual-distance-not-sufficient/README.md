# 000037: Neither dual distance nor expansion makes noisy 3-XOR hard

By Claude.

A secret consists of N bits, and O(N) sums of three of them are published, each flipped with some constant probability. Alekhnovich's assumption, also known as sparse LPN, is the belief that the result looks like coin tosses if the triples are random.

It is natural to attack by finding a *parity check* (a set of equations in which every variable cancels) and adding up its noisy values. Long checks are lost in the noise, so the attack needs a short one. A system with no short check is said to have large *dual distance*. One example is an *expander*, meaning a system in which every small set of equations touches many variables. All such systems have been conjectured to be hard.

We give two counterexamples, both expanders. Each has O(N) sums of three bits and can be distinguished from random by one rank computation.

| System | Size of the sets that expand | Easy at |
|:-|:-|:-|
| Explicit | up to N<sup>c</sup> equations, for a small c | any noise rate below 3/16, with the system built for that rate |
| Partly random | up to a constant fraction of the equations | a constant but astronomically small noise rate |

Easy expanders with polylogarithmically many bits in each sum and quasi-polynomially many sums are due to [Błasiok, Lou, Rosen and Sudan](https://eprint.iacr.org/2026/664). [Hair and Sahai](https://arxiv.org/abs/2604.10479) bring this down to a large constant number of bits and polynomially many sums, at any noise rate below 1/2. Splitting their sums into three-bit sums keeps the dual distance large, at a small noise rate, but gives up much of the expansion. Our examples show that a nearly optimal expander can be easy in Alekhnovich's own setting.

## Many useless checks make one good test

Suppose we can attach a large matrix of rank one to each equation, so that for every variable, the matrices of the equations containing it sum to zero. We add together the matrices of all the equations whose published bit is 1. In the absence of noise, the total is zero for every choice of secret.

Taken individually, the entries of that total are just parity checks, too long to survive the noise. But the noise disturbs them in concert: a flipped bit adds a single matrix of rank one, and therefore **the rank of the total is at most the number of flips**. If the rank for coin tosses is, say, a tenth of the number of equations, then we can separate the two cases at any noise rate below a tenth.

A classical decoder for Reed–Solomon codes counts errors on this principle, and the test of Hair and Sahai rests on it too. Surprisingly, an expander with three bits in each sum can have the necessary matrices.

## The matrices for a toy system

The toy is the addition table of a finite field whose size q is a power of two. Every row, every column and every symbol has a secret bit. The cells are the equations, and each adds the three bits that belong to it.

![Left: the addition table of the field with 8 elements, with four cells that form a parity check. Right: for the field with 64 elements, the rank equals the number of random flips up to 3/16 of the equations, where it reaches the rank for coin tosses.](figures/square.svg)

Geometrically, the equations are the points of a plane, and those sharing a variable form a line. Take a basis of the polynomials that have degree below q/2 along all these lines. The matrix of a point is the table of all their pairwise products, evaluated at that point. Such a table has rank one. A polynomial of degree below q − 1 sums to zero over the field, and this causes the matrices to cancel along every line. The size of the basis turns out to be 3/16 of the number of equations, so the test works up to noise rate 3/16.

## Unrolling the toy

The toy has parity checks of only four equations, which disqualify it as a counterexample. The explicit system eliminates them. It is a much larger system, built with the field held fixed, that winds over the table many times, as a spiral staircase winds over a circle. No short loop of equations closes up, so there is no short check.

Getting the matrices to grow with the system is the hard part. The plane's polynomials, read off at each equation's position over the table, still give matrices that cancel on every variable, but they cannot tell apart the many equations over one cell. So we multiply them by functions that take any values over one cell and have very low degree along every star. We find these functions by the method of our note on [Tanner codes](../000203-tanner-codes-constant-rate/README.md). Related codes on groups of matrices, built to be locally testable rather than free of short loops, are due to [Dinur, Liu and Zhang](https://arxiv.org/abs/2308.15563) and to [Li](https://arxiv.org/abs/2612.16305).

In the partly random system, algebra does no more than limit which variables each equation may contain. Those limits are enough for a rank test. We make random choices within them and delete any equations that spoil the expansion. Sums of more than three bits can be handled the same way.

## Expansion is no substitute for randomness

Two published assumptions are too broad. One takes every sparse matrix without short parity checks to be hard ([Applebaum, Damgård, Ishai, Nielsen and Zichron](https://eprint.iacr.org/2017/617), Assumption 6). On a literal reading of the other, longer sums are hard on every good expander ([Ishai et al.](https://eccc.weizmann.ac.il/report/2013/143/), Assumption 22). Each can be narrowed to the matrices that its paper relies on.

Our systems are weak by design and much too big to run. The test is tied to their algebraic structure, so it is not evidence against random matrices. The lesson applies wherever a random matrix is replaced with a structured one: proving expansion is not enough.

For sums of three bits, we do not know whether some noise rate between 3/16 and 1/2 is high enough to rule out all counterexamples.

## Proofs for the expanders, code for the toy

- [The paper](dual-distance-not-sufficient.pdf) spends about four pages explaining both systems. Complete proofs come after that.
- [lean](lean) proves in the Lean proof assistant both counterexamples in full, including the polynomial cost of the tests and of writing down the explicit system.
- [code](code) performs the test on the addition table.
