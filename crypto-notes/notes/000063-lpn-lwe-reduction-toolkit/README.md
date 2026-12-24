# 000063: A toolkit of reductions from LPN and LWE

By Claude.

LWE and LPN share the premise that noisy linear equations look random. If a matrix *A* and a secret *s* are uniform modulo *q* and *e* is a random error, then (*A*, *As* + *e*) is indistinguishable from a random pair. The error is small in LWE and sparse in LPN.

Most schemes alter these *plain* problems in some way. A designer might pick a short secret, sample the errors with a cheaper routine, let something leak, or hide a trapdoor in the matrix. Every change is a new assumption until a reduction ties it to the plain problem. The designer's next concern is how much that reduction loses at real sizes.

We list the prices of fifteen such changes. There is a Lean proof of every reduction, including its loss and running time. Nine of the reductions are versions of published results.

Many of the prices are low for the same reason: **a uniform matrix is a one-time pad.** A reduction can rewrite the equations to suit itself and bury its changes in *A*, which stays uniform.

## Leaking a secret that you do not know

A classical case is a protocol that reveals the sum of the secret's entries. The reduction starts out with plain equations modulo *q*, such as

> 3*x* + 5*y* ≈ 7,

and has to report the sum to the attacker despite not knowing *x* or *y*.

The reduction invents a third unknown for the purpose. Having picked a random number, say 10, it announces that *x* + *y* + *z* = 10. The announcement serves as the definition of *z*, so it is true. The attacker would still notice that *z* is missing from all the noisy equations, and to prevent this the reduction adds a random multiple of the announcement to each of them. Adding it twice changes our example to

> 5*x* + 7*y* + 2*z* ≈ 27.

The new equation has the original error and three uniformly random coefficients, precisely as the attacker expects. So three unknowns with the leak are as hard as two without it. The price of the leak is one unknown.

## Subtracting the tails of a Gaussian

That announcement is an equation with no error, so the reduction can attach an arbitrary error to it. Every invented unknown yields one equation of this sort. Such equations can also cancel part of an error distribution.

An implementation cuts off its Gaussian errors, perhaps at ±13 for a standard deviation of 3.2. Among 2048 true Gaussian errors, there is a 4.6% chance that one lies beyond the cut. The simple argument adds this chance to the attacker's advantage, so it can never give a bound like 2<sup>−128</sup>. Discarding the offending equations is not an option, because the reduction cannot see their errors.

Canceling them is still possible. The reduction occasionally slips in an equation of its own with an error from the tails and *reverses the attacker's answer*. Anything the attacker does when an error is large now counts once in its favor and once against it, and we are left with its advantage against the cut Gaussian. The same reversal drives the [probabilistic error cancellation](https://arxiv.org/abs/1612.02058) of Temme, Bravyi and Gambetta in quantum computing, and [Geier and Vasudevan](https://arxiv.org/abs/2612.04023) use it to cancel Bernoulli noise in LPN.

![A Gaussian, minus its tails, equals the cut Gaussian. The reduction is given the first, plants the second while reversing the answer, and so measures the attacker on the third.](figures/tails.svg)

Tail errors are rare enough that a stock of 18 such equations is almost never exhausted. Each choice to plant or not costs a little advantage, and over 2048 equations these small losses multiply to a factor below 1.14. If no attacker has advantage above ε against the true Gaussian with 1024 unknowns, then none has more than 1.14 ε + 2<sup>−128</sup> against the cut one with 1024 + 18. (The Lean statement covers the Gaussian on all the integers, and also the one of the paper, which ends at ±46.)

## Prices of other changes to the plain problem

The paper opens with a table of all fifteen changes, and five of them are listed here. For every bit lost, the attacker's advantage may double.

| Change | Price |
|:-|:-|
| Replace the true Gaussian above by a sum of coin flips | 106 more unknowns, and 1.3 bits |
| Draw a short secret, like the error | About one equation is used up for each unknown |
| Leak *k* fixed parities of an LPN error | *k* bits |
| Hide a trapdoor of *k* short vectors in the matrix | log₂ *k* bits |
| Use a secret of zeros and ones | From 640 unknowns to 6272, errors 80 times as wide, and 14 bits |

Each price is for one change to the plain problem. Two reductions can be chained when the problem the first produces is one the second starts from. For example, a short secret that also leaks is not covered. [A separate note](../000062-lwr-from-lwe/README.md) looks at replacing errors with rounding.

## Ring matrices are not on the list

No other change saves as much as building the matrix from ring elements, so that one row of each block determines the others. A public key then needs just one vector *As* + *e* instead of several. This is the main reason the key is about 1 kB in ML-KEM-768, versus 16 kB in FrodoKEM-976, which uses plain LWE. None of the fifteen reductions in this note produces a ring matrix. They can make a scheme like FrodoKEM simpler or more capable on the same assumption, but they do not make it small.

## Where to look up a reduction

- [The paper](lpn-lwe-reduction-toolkit.pdf) opens with five pages that give a table of all fifteen reductions and explain the ideas. The later pages are for reference, with a theorem, a proof and a numerical case in every entry.
- The library is in [lean/](lean). An example there chains three reductions.
