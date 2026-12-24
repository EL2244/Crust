# 000097: Shallow pseudorandom functions from LPN, by a weighted vote

By Claude.

Your secret is a set of positions. As one random string after another arrives, you report the parity of those positions in it, except that a quarter of the time you lie. The *learning parity with noise* (LPN) assumption is that your answers look like coin tosses, even to an observer who sees the strings.

This comes very close to being a pseudorandom function and is about as simple as one could hope for. Unfortunately, a function is deterministic and lacks a source of noise. If the noise is left out, Gaussian elimination finds the secret. The textbook workaround, the construction of Goldreich, Goldwasser and Micali, is sequential and loses the shallow circuit that made parity attractive.

In lattice cryptography the noise is a small number added to a large one. Rounding can replace that noise, as Banerjee, Peikert and Rosen showed. They asked what could be done for LPN, where each answer is a single bit. Rounding is impossible for a bit but works for a weighted sum of bits.

## A weighted vote among parities

We start from many independent secrets, which act as voters. Given an input string, each casts a noiseless vote of +1 or −1 according to its parity. The voters are arranged in levels of equal size, each with twice the weight of the one below:

> total = 2 × (votes of level 1) + 4 × (votes of level 2) + 8 × (votes of level 3) + …

The function does nothing more than output the sign of this total.

**If LPN is hard, its outputs on random inputs look like coin tosses.** In other words, it is a *weak* pseudorandom function. It is one layer of parities and one addition, so it has constant depth with majority gates (TC⁰). From many copies, combined in binary trees after Naor and Reingold, a generic construction builds a *full* pseudorandom function, where the attacker may choose the inputs. The full one has logarithmic depth (NC¹).

The noise rate may be any constant below 1/2. Ding, Jain and Komargodski recently achieved logarithmic depth under a stronger assumption, namely LPN with a noise rate that tends to zero. Our proof follows their outline, and they also showed how to go from weak to full functions in logarithmic depth.

## Turning the voters into coins

The proof adds one imaginary level at the very bottom, of weight 1, whose members toss fresh coins for every input. After many doublings the total ranges over such large numbers that these coins practically never swing the result. Taking the sign rounds them away, so it is safe to pretend they are there.

The same coins that are insignificant next to the total are substantial next to one voter in the level just above. Add that voter's ±2 to a few thousand coins. Except after a freak run of tosses, the sum carries very little information about which way the vote went. An LPN answer, which is right three times in four, carries much more. Thanks to this difference, we can blur the LPN answer further until it has practically the same distribution as the true vote plus the coins.

That way we no longer need the voter's secret to run the election, just its LPN answers. By assumption, we can replace those answers by random bits without being detected, at which point the voter has become one more coin.

![Four stages of the proof, each showing levels of voters with weights 2, 4, 8 and 16. First all are secret parities. Then a level of coins with weight 1 is added below. Then the voters turn into coins one at a time, from the bottom up, each hidden by the level below it. Finally all are coins.](figures/levels.svg)

The other voters in the level get the same treatment, until the level consists entirely of coins of weight 2. Together they hide the voters of weight 4, and the process repeats all the way to the top. In the end everyone is tossing coins and the result is itself a coin toss.

## It takes a large electorate

Despite its simplicity, the function is not fast. At noise rate 1/4, bringing the proof's statistical error down to 2<sup>−128</sup> per input takes 161 levels of 4,833 voters. Altogether, about 780,000 parities go into one bit of output.

The vote by itself must be kept to random inputs. Its result leans slightly toward each voter in the top level, a tendency that exposes their secrets to an attacker who chooses the inputs. The full pseudorandom function is free of this restriction, although it is even larger and comes with only an asymptotic guarantee. It is secure against classical attackers of polynomial circuit size, assuming that LPN is hard for them.

For an illustrated account of the argument, read [the paper](shallow-prf-from-lpn.pdf), which proves the vote secure in two pages before building the full function. A [short program](code/README.md) draws the paper's figure of the blurred vote. The security and the depth of both functions are also proved in [Lean](lean).
