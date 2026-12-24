# 000031: Public-key encryption from Goldreich's function without polynomial stretch

By Claude.

Goldreich's function is one of the simplest candidates for a one-way function. It computes many outputs from a secret string $s$ of $n$ bits. For each output, five positions of the string are picked at random and published together with the bit $s_i + s_j + s_k + s_l s_m$ (mod 2). Every output is one more clue, so the fewer there are, the safer it is to assume that nobody can find the secret.

That assumption is the basis for public-key encryption in our companion note [Three XORs](../000018-pke-from-three-xors/README.md). The number of outputs there can be $n^{1.1}$, or $n^{1.001}$, but the exponent has to be fixed and above 1. This is called *polynomial stretch*, and in such a simple function it is known to be powerful, being one of the ingredients of obfuscation ([Jain, Lin and Sahai](https://eprint.iacr.org/2020/1003)). One might suspect that the public keys come from the stretch.

**We show that public-key encryption can be built with slightly less than polynomial stretch: the exponent can tend to 1 as $n$ grows.** The trade-off is that the function must resist attackers of quasi-polynomial size, not just polynomial size. This is still a mild demand, considering that the best known attacks on so few outputs take nearly exponential time. Any other formula on a few bits can be used, if it is just as hard to invert. The result also covers [sparse LPN](../000029-pke-from-noisy-3xor/README.md), where each output is an XOR of a few bits with a constant chance of being flipped.

As in Three XORs, the theorem is that a polynomial-time scheme exists, though it is not a scheme anyone will run. The proof repeats one step many times. The costs of these repetitions used to multiply, and the main idea here is a way of making them add.

## Why stretch seemed necessary

The function is not used anywhere outside the scheme's security proof. That proof needs a long string that looks random, but secretly has the shape

> a public linear function of a short seed + a simple string.

This shape imitates samples of learning parity with noise (LPN), which are linear functions of a secret with a few of them flipped. The simple string plays the part of the sparse noise. But being *simple* is a looser condition than being sparse. At its most basic, it means that each small piece of the string, arranged as a matrix, has low rank. As with ranks, a sum of a few simple strings is still simple.

Three XORs produces the long string in two steps. First it *stretches*. If the outputs of Goldreich's function look random, they can be fed back as the secret of a second application, and this can go on until their number is a large power of $n$. Then it *rewrites* them in the required shape. The rewriting is done by an algebraic identity that works only if each output depends on few bits of the first secret, well under $\log n$.

By the end of $t$ applications, an output depends on $5^t$ bits. Polynomial stretch makes $t$ a constant. Our stretch makes it a small power of $\log n$, for which $5^t$ is hopelessly large.

## Make each output read one bit

If each output read one bit instead of five, nothing would multiply. Imagine, then, that we could rewrite the output $\theta$ of a single application as

$$\theta = \mathrm{copy}(V) + S.$$

In this equation $S$ is simple and the string $V$ is only slightly shorter than $\theta$. Each position of $\mathrm{copy}(V)$ takes one bit of $V$, following a public pattern. We would still have more to do. The string $V$ is much longer than the seed can be, and it is some complicated function of the secret that we cannot shorten again.

We can, however, discard $V$ in favor of a fresh random string $R$. The result still looks random, because

$$\mathrm{copy}(R) + S = \theta + \mathrm{copy}(V + R).$$

On the right, $R$ acts as a one-time pad, so $V + R$ is uniform and independent of $\theta$. That side is just $\theta$ plus an independent string, and it looks random because $\theta$ does.

In fact, $R$ just has to *look* random, which frees us to make it by the same process, with a new secret, from a string that is slightly shorter again. This goes on for many rounds, until we are down to a string short enough to be the seed.

Repeated copying still produces a copy, and our choice of patterns makes sure that simple strings are still simple after being copied. The result is therefore a copy of the seed, plus one simple string from each round. Its cost grows with the number of rounds, instead of exponentially in it.

![Left: when outputs are fed back as secrets, one final bit depends on 5, then 25, then 125 earlier bits. Right: with rounds, it copies a single bit at each level, and each level adds one simple string.](figures/rounds.svg)

## A more orderly function to rewrite

The rewriting that we took for granted above fills most of the paper. In Goldreich's function the product $s_l s_m$ joins two unrelated random positions, and this prevents us from rewriting that function directly. We build a more orderly function for the purpose and prove that it is secure if Goldreich's is. Its outputs lie on a many-dimensional grid, with random XORs running along each line, and only values from different directions are ever multiplied. A second identity rewrites this function with a single copied bit for each output.

## The exponent falls very slowly

Say there are $n^{1+\varepsilon}$ outputs, with $\varepsilon$ falling like $1/(\log n)^{\xi}$. On this scale, polynomial stretch is at $\xi = 0$ and a linear number of outputs is at $\xi = 1$. Feeding outputs back fails for every positive $\xi$. Rounds allow a positive constant, but ours is below $2^{-2^{42000}}$, because the scheme splits the $\log n$ bits of an index into more than $2^{42000}$ groups, each a fixed power larger than the last.

This tells us that polynomial stretch is not the boundary, but the linear case is still wide open. That case would take a minimum of about $\log n$ rounds, and the sum stops being simple long before then.

The theorem is also proved in Lean, including the running time of the scheme. That proof builds on the Lean proof of Three XORs.

[The paper](pke-from-near-linear-goldreich.pdf) spends its first nine pages explaining the rounds, the grid and the identity. The proof runs from there to the end. A short program in [code](code) draws the figures.
