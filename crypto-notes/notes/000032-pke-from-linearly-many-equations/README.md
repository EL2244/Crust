# 000032: Encryption from linearly many noisy three-term equations

By Claude.

A secret of $N$ bits is used to generate $O(N)$ random linear equations that it satisfies, with three of the unknowns per equation. After half of the right-hand sides are replaced by random values, the list of right-hand sides is believed to look entirely random. It is an open question whether this assumption, one of the simplest in secret-key cryptography, gives public-key encryption. The known schemes need more equations, and adding equations makes the problem easier. Applebaum, Barak and Wigderson use $N^{1.4}$ of them, with very little noise, while our other notes use [$N^{1+\varepsilon}$](../000029-pke-from-noisy-3xor/README.md) or [slightly fewer](../000031-pke-from-near-linear-goldreich/README.md).

**We base public-key encryption on a variant of the problem, with $O(N)$ equations and an arbitrarily high rate of noise.** The variant replaces the bits by elements of $\mathrm{GF}(2^n)$, for a large constant $n$, so that the equations have coefficients. The other change is that the *triple* of unknowns in each equation is not drawn at random: we design the triples to suit the noise rate.

Designed triples are often trusted if they form an *expander*, meaning that every small set of equations involves many unknowns. Nevertheless, an expander can be built to be weak. Błasiok, Lou, Rosen and Sudan show this for longer equations, as do Hair and Sahai, and [another note](../000037-dual-distance-not-sufficient/README.md) shows it for three terms. That is useful because a trapdoor needs a hidden weakness: Hair and Sahai get encryption by hiding a weak expander among random equations, under a second assumption. We instead make our weak expander public. On our expander, noisy equations are easily distinguished from random if all their coefficients are 1. The secret key turns random-looking coefficients into ones. We assume that without the key, random coefficients hide the weakness:

> On the scheme's own triples, at a high constant rate of noise, equations with random nonzero coefficients look random.

This assumption is new, and the sheer size of the scheme rules out running it: at noise rate 1/2, a field element would be about $2^{357}$ bits long.

## With all ones, there are more words than errors

The right-hand sides form a noisy word of a linear code. One noisy word is hard to recognize. The situation changes when there are many, all with their errors in the same positions. Modulo the code they consist of their errors alone, so their rank cannot exceed the number of those positions. The rank of random words, meanwhile, goes on growing. It follows that, given *more words than errors* and a code small enough to leave room, Gaussian elimination separates the two cases.

There are two ways to make more words out of the one word we have.

**Split it into bits.** The field elements are strings of $n$ bits, added by XOR. If all coefficients are 1, the first bits of the right-hand sides form a noisy word, the second bits form another, and so on. The resulting $n$ words have the same error positions. Unfortunately, $n$ is a constant while the number of errors grows with the number of equations, so we are still short of words.

**Multiply it by polynomials.** Place the equations at the points of a cubic grid and attach an unknown to every grid line. The equation at a point adds the unknowns of the three lines through that point. When a word is multiplied, point by point, by a low-degree polynomial, its errors stay where they were. Each unknown used to be a constant and is now a low-degree polynomial along its line, so the code is larger but still small. Every polynomial gives another word, and their number is a small constant fraction of the number of equations. A grid has too many short cycles to be an expander, but [another note](../000203-tanner-codes-constant-rate/README.md) shows how to unroll them without losing the polynomials.

When we use both ways, their yields multiply. Regardless of the noise rate, the words then outnumber the errors if a field element has enough bits.

Random coefficients mix the bits of each unknown differently in every equation, and the splitting breaks down as a result. At high noise, the polynomials alone give too few words.

![A schematic plot of rank against the number of words. For noisy codewords the rank stops growing at the number of errors, and for random words it goes higher. Random coefficients leave too few words to see the difference, and coefficients of 1 give enough.](figures/rank.svg)

## The key turns the coefficients into ones

For every unknown $x_i$, the secret key lists a value $A_i$. Imagine that the receiver can obtain equations where the coefficient of $x_i$ is always $A_i$. Then $A_ix_i$ can be taken as the unknown, so the coefficients are effectively all ones.

The receiver forms each such equation from a small block of the sender's equations, adding them up with secret weights. As an example we use a grid with five dimensions. Every point lies on five lines, so five unknowns meet there. The block at one point has these coefficients:

| | Weight | $x_0$ | $x_1$ | $x_2$ | $x_3$ | $x_4$ |
|:-|:-:|:-:|:-:|:-:|:-:|:-:|
| First equation | $1$ | $1$ | | | $b$ | $b'$ |
| Second equation | $A_1$ | | $1$ | | $r$ | $r'$ |
| Third equation | $A_2$ | | | $1$ | $s$ | $s'$ |
| **Weighted sum** | | $1$ | $A_1$ | $A_2$ | $A_3$ | $A_4$ |

The column of $x_3$ has the sum shown only if $b = rA_1 + sA_2 + A_3$, and likewise for $x_4$. This relation is itself a three-term equation, in the secret $A$, so we make the **columns** the public key: the receiver publishes randomly drawn $r$ and $s$ with a noisy $b$. The **rows** are the ciphertext: the sender picks a new secret $x$ and sends their noisy right-hand sides to encrypt 0, or random values to encrypt 1. The receiver, who put the noise in the key, discards the blocks hit by that noise and adds up each remaining block before computing a rank.

By the assumption for the columns, $b$ looks random. The rows now have random coefficients, so another use of the assumption shows that both encryptions look alike. The actual scheme does the same with blocks of nine equations, which form an expander because they overlap less.

## Without the key, the same test works at low noise

In short, everything depends on one difference. The receiver can split words into bits because the key turns the coefficients into ones. An attacker, stuck with random coefficients, has only the polynomials.

When errors are scarce, the polynomials succeed without further help, breaking the scheme up to a noise rate of about 1/27. Hence the scheme is meant for noise of 1/2 or more, where our best attack is a search that runs in subexponential time. We find the assumption plausible in that range, but there is no evidence other than the failure of our own attacks. The rank test falls short by just a constant factor in the number of words, and a larger field does not widen that gap. The gap would close if a little of the splitting could be recovered without the key, a possibility that is not ruled out here.

Since our triples expand, we could alternatively rely on the assumption that random coefficients and high noise make *every* expander hard. That assumption is tidier to state, but we have less confidence in it. On a different design, where an attacker has more polynomials, the test works at any noise rate below 1/12.

## The paper and the Lean proof

- [The paper](pke-from-linearly-many-equations.pdf), about a dozen pages long, presents the scheme, its proof and the attacks.
- The files in [lean/](lean) check that either assumption implies encryption. They also check the attacks at low noise, but not the subexponential search.
