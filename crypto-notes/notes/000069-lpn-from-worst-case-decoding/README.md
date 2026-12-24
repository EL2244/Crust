# 000069: LPN from decoding a worst-case code

By Claude.

*Learning parity with noise* (LPN) asks us to solve random linear equations mod 2 when a few of them are wrong, or in other words to decode a random linear code. This problem is the foundation of Alekhnovich's public-key encryption scheme. But why should random codes be the hard ones? Lattice cryptography can answer that question: if you can solve random instances, you can solve a problem on every lattice. For codes, [Brakerski, Lyubashevsky, Vaikuntanathan and Wichs](https://eprint.iacr.org/2018/279) gave such an answer when the noise is very high, and [Aggarwal, Gupta, Nguyen, Tan and Vasudevan](https://eprint.iacr.org/2026/1168) reached the low noise of Alekhnovich's scheme from a pair of problems. This note gets there from decoding alone.

> Anyone who can break Alekhnovich's scheme can efficiently correct n<sup>0.24</sup> random errors in **every** good self-orthogonal binary code of length n.

The scheme has k unknowns and k<sup>1/2 − ε</sup> errors. The exponent 0.24 applies when ε < 0.02; in general it can be any exponent below 1/4 − ε/2. A code is *good* if its minimum distance is a constant fraction of its length. It is *self-orthogonal* if any two codewords have dot product zero. Attackers and decoders are circuits of polynomial size, and an attack that works at infinitely many key lengths gives a decoder that works at infinitely many code lengths. The best known decoders that work for all such codes take time exponential in the number of errors.

To break the scheme is to solve LPN, so the job of the proof is to make a decoder out of an LPN solver. The idea is that the solver is useful even when it fails, because each failure shows how to test one more position for an error.

## Give the solver the wrong kind of equations

A noisy codeword has n bits, each a linear equation in the message. The errors mark which equations are wrong. The solver expects random equations, so we mix ours: we repeatedly choose a random set of positions and add up their equations.

We have to decide on a size for the set. If every position joins it with probability 1/2, the sums have perfectly random coefficients, but they are wrong half the time and tell us nothing. A small set usually misses the errors but leaves the coefficients far from random.

We give the solver the short sums anyway. Either it solves them and we have decoded, or it fails and has thereby told them apart from random equations. This dichotomy is the key to the reduction of Aggarwal et al., who assume that both tasks, decoding and telling noisy words of the dual code from random words, are hard for some very redundant code. For a self-orthogonal code, either outcome tells noisy codewords from random words, so a later form of their reduction, by [Geier and Vasudevan](https://arxiv.org/abs/2612.04023), can rest on this one task, provided that no efficient test has a noticeable advantage. We show that a failure leads all the way to decoding, so we need to assume hardness only for decoding.

## A failure gives a detector

The decoder first practices on noisy codewords it has made itself, where it knows the answer. Suppose the solver fails on short sums. We know it works on random coefficients, and we can get there gradually: at each step we let one more position join the sums with probability 1/2, skipping only our own few errors. The solver's success rate must move at some step, so there is a position i that it can feel: it succeeds a little more or less often depending on whether i is part of one of the sums.

In the word we really want to decode, the errors also form a small random set of positions. We do not know that set, but we can compute the coefficients of its sum. If G is the generator matrix, then the sum over a set v has coefficients Gv. In a self-orthogonal code G sends every codeword to zero, so

> G (codeword + errors) = G (errors).

Using this identity, we can slip the unknown set of errors into a practice sum and let the solver feel whether i is in it. Over many runs, with and without flipping position i, we watch which way the success rate moves.

The effect is tiny and could be overwhelmed by the other errors, so we mix in many random sets of the same size to mute them. Add the random sets one at a time. At some step, adding a set barely changes the effect of flipping i, compared with the size that the effect already has. We put the errors at that step, and the sign of the effect shows whether i is among them. A large multiple of the logarithm of the solver's faint advantage is enough sets, so the sums stay short. The result is a *detector*, which reports whether position i is in error.

## The failures run out

When a detector finds its position free of error, that position can join the sums with probability 1/2 without making them any noisier. We go back to practicing with these better sums. If the solver fails again, we get a detector for a new position. This cannot go on forever. Once all but a few positions are cleared, the minimum distance guarantees perfectly random coefficients, and on those the solver is bound to work.

![Three stages of the decoder. A bar for each position shows how likely it is to join a sum. At first all bars are low. Each failure of the solver gives a detector, and the bars of cleared positions rise to 1/2. At the end only the errors and a false alarm have low bars.](figures/sums.svg)

Detectors are sometimes mistaken, and one missed error would spoil every sum. The full proof guards against this by trusting the detectors gradually. Rough detectors allow somewhat longer sums, those sums give better detectors, and the cycle repeats.

In the end the sums can start out just a little longer than the set of errors hiding in them. With w errors, a sum of that length is wrong with probability a little above w²/n. Comparing this with the noise rate of Alekhnovich's scheme, about 1/√n, explains why w is just below n<sup>1/4</sup>.

## Higher noise, a converse, and the question of chosen errors

The number of errors in the reduction can rise to nearly √n if the solver tolerates the higher noise. [Another note](../000053-pke-from-lpn-beyond-alekhnovich/README.md) builds public-key encryption from LPN at those noise rates. Between them, these results show that public-key encryption exists unless one efficient decoder corrects n<sup>0.49</sup> random errors in every good self-orthogonal code.

One possible worry is that self-orthogonality makes decoding easy. We prove a converse: a decoder for all these codes would solve LPN, though at a much lower noise rate than Alekhnovich's. The reduction and its converse locate the worst-case problem between LPN at two noise rates.

Only the code is worst-case. The detectors are trained on random errors and might be fooled by chosen errors. [Geier and Vasudevan](https://arxiv.org/abs/2612.04023) handle worst-case errors, assuming that the two tasks above are hard and that the second is hard even for someone who knows the errors. It is an open question whether worst-case errors can be handled from decoding alone. The result is also purely asymptotic: the proof takes hold only at lengths so huge that it is no guide to key sizes.

## Where to read the theorems and proofs

[The paper](lpn-from-worst-case-decoding.pdf) states the theorems in Section 1 and explains the decoder in Section 2. It then gives the proof in Section 3 and proves the converse in Section 4. [The Lean development](lean/README.md) proves the reduction, with its running time, and the converse. From the hardness of decoding it derives the security of Alekhnovich's scheme and, by importing the other note's proof, public-key encryption at the higher noise rates.
