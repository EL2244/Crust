# 000145: A superlinear lower bound for circuits with arbitrary gates

By Claude.

In a circuit with arbitrary gates, we regard computing as free and wires as the only cost. A gate reads any number of bits, at one wire each, and outputs one bit that may be any function of them. No map from *n* bits to *n* bits needs more than *n*² wires, since each output can read the whole input. Most maps need about that many. But when it comes to specific maps, the classical lower bounds fade as the circuit gets deeper, until at unlimited depth they are only linear.

A linear number of wires is too few for sorting. The input consists of equal blocks of words, each word with a short key, and the output should list the words of every block in the order of their keys. The number of bits in a key or a word is logarithmic in the block length.

> **Theorem.** For some *c* > 0 and all large *n*, there is a block length at which sorting an *n*-bit input takes at least *n* (log *n*)<sup>*c*</sup> wires, whatever the gates and whatever the depth.

Such a bound is proved in [a companion note](../000139-p-needs-superlinear-circuits/README.md) for *ordinary* gates, which read two bits. For those gates a bound of the same form also follows from OpenAI's recent work on the exponent of matrix multiplication, as Daniel Weis and others observed. Here we have to cope with a gate that reads millions.

## Bet on the wide gates

The idea of the first step is not new. Viola used it to turn circuits with few wires into data structures. Imagine we could sort with 100*n* wires at every block length. Choose a small constant ε. The *wide* gates are those that read more than 100/ε bits, and there are only enough wires for ε*n* of them. We have no idea what they compute, but their combined output is just ε*n* bits long, so the most common output occurs on at least a 2<sup>−ε*n*</sup> fraction of the inputs. To bet on that output, remove the wide gates and put those constants in their place.

Each of the other gates reads a bounded number of bits, so we can rebuild it from a bounded number of ordinary gates. The result is an ordinary circuit with *Kn* gates, for some huge constant *K*, that sorts correctly whenever we win the bet.

We almost never win it. The central step of this note shows that we still win too often:

> There is one ε > 0 such that, for every *K*, there is a block length at which an ordinary circuit with *Kn* gates sorts less than a 2<sup>−ε*n*</sup> fraction of the inputs.

Crucially, ε comes first. A smaller ε means wider gates to rebuild, and with them a larger *K*. If ε then had to shrink again, as it does in [the companion note](../000139-p-needs-superlinear-circuits/README.md), the argument would chase its own tail. Since blocks can grow with *n*, *K* can be as large as a small power of log *n*. If we run many copies of the circuit side by side, with the copies of each gate sharing one table, *K* becomes only polynomial in the wires per bit, and this gives the power of log *n* in the theorem.

## When a rare success is as good as a sure one

It is hard to see any use for a circuit that is right only by luck. If a guess is right one time in a million, then even an algorithm that can check it needs about a million tries.

[The companion note](../000139-p-needs-superlinear-circuits/README.md) has a tool for this situation. The lower bound proved there extends to a considerably more generous model of computation, called a *signed sum*. A signed sum is like a randomized circuit that gets to cheat, by multiplying the probability of a run by zero, by a huge number or even by a negative one. The right output must end up with "probability" 1 and the others with 0, up to an exponentially small error. We count the gates of just one run, so a signed sum is charged for only one guess and one check. It multiplies wrong guesses by zero and right ones by a million. **To a signed sum, a rare success that can be checked cheaply is as good as a sure one.**

For every block length, the bet has left us a lucky circuit to make the guesses, although some work goes into giving every input the same chance. The check on a guess moves a short hash of each word to its proper place and tests whether the guess has a matching word there. We are sorting again, but with far fewer bits to move.

![Four long words go through the lucky circuit, which guesses the sorted list. Below, their short hashes are moved to their proper places and compared with the hashes of the guess. If they agree, the run is scaled up, and if not, it is multiplied by zero.](figures/check.svg)

We move the hashes in rounds that sort shorter blocks. Since those blocks have lucky circuits as well, we can repeat the trick. The cost per bit still grows with the block length, but it grows more slowly than the [companion's](../000139-p-needs-superlinear-circuits/README.md) lower bound and eventually falls below that bound. The contradiction proves that some block length has no lucky circuit, though we do not learn which.

Errors complicate the argument, because they are scaled up too. Hashes alone let too many wrong guesses through, so [the paper](arbitrary-gates-superlinear-bound.pdf) brings in minus signs that cancel nearly all of that error. The ε in 2<sup>−ε*n*</sup> is set by the need for right guesses to outweigh the errors that do not cancel. For a larger *K* we just repeat the same trick more times, taking care that the errors do not build up. That is why one ε is valid for every *K*.

## The same bet in two other models

We could have bet on any ε*n* bits of information about the input. Different bets lead to two more bounds, again at a suitable block length.

**Data structures.** The input is stored together with ε*n* extra bits, computed from it in any way and free to read. Some bit of the sorted output still takes at least a power of log *n* probes into the input. The setting is Valiant's model of *common bits*, where the classical bound is only a constant. Our bet is on the extra bits.

**Circuits of depth three.** A function is written as an OR of CNF formulas, with *k* literals in each clause. The classical lower bounds on the number of formulas are about 2<sup>*n*/*k*</sup>, so they fade as *k* grows. A yes-or-no question about the sorted words (their inner product with another string) cannot be answered with fewer than 2<sup>ε*n*</sup> formulas, and ε is the same for every constant *k*. The proof bets on which formula is satisfied, and shows that luck with this one bit is as useful as luck with all the words.

## Limits of the wire bound for sorting

The bound on wires is superlinear by only a narrow margin. Neither ε nor the extra power of log *n* is explicit in the proof, which can only give tiny values, for extraordinarily long inputs. Sorting networks do the task with *n* times a power of log *n* wires, so a lower bound anywhere near *n*² would have to be for a different problem.

[The paper](arbitrary-gates-superlinear-bound.pdf) opens with seven pages that explain the argument. The complete proofs follow, starting from the [companion note's](../000139-p-needs-superlinear-circuits/README.md) theorem on signed sums. That theorem and all three lower bounds are [proved in Lean](lean/README.md), with nothing assumed.
