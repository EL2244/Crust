# 000074: Public-key encryption if random 3-SAT is hard to refute

By Claude.

You would almost certainly be right to guess that a random 3-SAT formula, with *n* variables and many more than *n* clauses, is unsatisfiable. Being sure is another matter. A circuit *refutes* random formulas if it answers "unsatisfiable" for at least half of them and never gives that answer by mistake. An eigenvalue computation does this in polynomial time for formulas with a large multiple of *n*<sup>1.5</sup> clauses. For any smaller exponent, no efficient method is known.

**We prove that public-key encryption exists under the hypothesis that, for all large *n*, circuits of polynomial size cannot refute random formulas with *n*<sup>1.499</sup> clauses.** If refutation is subexponentially hard, then indistinguishability obfuscation also exists.

The key length is a polynomial, but its degree is vast: one can take the logarithm of the key length five times and still have a number above 42 000. The interest of the result lies in the hypothesis. Cryptographers normally start with a way to generate a hard problem together with its solution, as when they multiply two primes or plant an assignment in a formula. We do not plant anything. We assume only that every small circuit that calls half of all formulas unsatisfiable is wrong somewhere, perhaps on a formula nobody could find. In general, hardness in this sense is not known to imply even a one-way function.

## A cipher that nobody can run

A forger plays a game against an inspector. The forger submits formulas, under the rule that at least half must be satisfiable. The inspector picks a small circuit to tell them from random formulas. No mixture of circuits can catch every forger, or else a vote among those circuits would refute. We can now apply the minimax theorem to conclude that there is one forger who fools every small circuit. This step follows Santhanam.

Forged formulas give a cipher. The sender publishes some forged clauses for the bit 0, or fresh random clauses for the bit 1. To an outsider the clauses appear random in either case. But a solution of the formula satisfies every clause of the first kind and falsifies one in eight of the second, and this difference makes it a secret key that reads the bit. The sender should use several formulas, to be almost sure that one of them has a solution.

This is only secret-key encryption. Worse, we cannot run it, because the minimax theorem does not explain how the forger finds his formulas. Even with these defects the cipher has two virtues. There are many more clauses than variables, so a short key reads a long message. Decryption is also very simple: it reads only three bits of the key to check a clause.

## It is enough that the cipher exists

The cipher is a means of proving the security of a different scheme, the public-key scheme in our note [Three XORs](../000018-pke-from-three-xors/README.md). Users of that scheme do not see a formula at any point. They just compute with random codewords of public linear codes.

For its security, the scheme depends on a kind of puzzle. We are shown two strings for each bit of a secret. One was computed from the secret by a public circuit, and the other is noise. The bit decides which string is the noise. The puzzle is solved when we have found the secret.

The security proof disguises a given puzzle as something honest users might have made. An attacker who breaks the scheme then solves the puzzle. The disguise is the result of encrypting the puzzle's circuit gate by gate, and the cipher for this must have a short key and a simple decryption. The forger's cipher is adequate after some tuning. Only the reduction has to run it, and the reduction is a circuit, which can have forged formulas and their solutions wired in.

## Why 1.499?

Most of our work goes into showing that the puzzles are hard. From any formula that passes some simple tests of randomness, we build a puzzle. If the formula is satisfiable, the secret is an assignment that satisfies nearly all its clauses. A random formula has no assignment that good, so a circuit capable of solving every puzzle would find nothing. Its failure would prove the formula unsatisfiable.

We do not know the secret when we build this puzzle. We read the clauses as linear equations in the secret, a few of them wrong, and take sums of equations in which nearly all the variables cancel. A sum must be short to avoid the wrong equations. Short sums with this much cancellation become easy to find as the number of clauses approaches *n*<sup>1.5</sup>.

## Fewer clauses, and LPN

A different argument makes the puzzles hard using fewer clauses but more assumed hardness. The formulas now have about 2<sup>(log *n*)<sup>0.51</sup></sup> clauses per variable, less than any power of *n*. The best known algorithms run in nearly exponential time on them. If circuits of size 2<sup>*n*<sup>0.51</sup></sup> cannot refute, then ordinary learning parity with noise (LPN) is hard for circuits of polynomial size, at every constant noise rate. For this result, forged formulas disguise the puzzle as an instance of a standard decoding problem, which leads both to LPN and to a variant of the encryption scheme of Debris-Alazard, Gaborit, Neveu and Ruatta.

![A map of hypotheses, with the number of clauses across and the assumed hardness upward. Known algorithms make everything above the diagonal false. Our theorems cover the bottom right corner, at n^1.499 clauses, and the top left, above hardness 2^(n^0.5). Feige's hypothesis is at the bottom left.](figures/hypotheses.svg)

## How strong are these refutation hypotheses?

The points of this map are hypotheses, which get stronger upward and to the right. Feige proposed the weakest one in 2002, for polynomial time and a constant number of clauses per variable. Even if it holds against circuits, it is open whether encryption follows. All the attackers we consider are classical.

We are not offering new hard instances. Refutation is believed to be hard because suitably planted formulas seem to look random. If they do look random at *n*<sup>1.499</sup> clauses, then we already have encryption, by the scheme of Applebaum, Barak and Wigderson. The gain is that we do not count on any known way of planting to work. If refutation is hard, then hard formulas with solutions exist, and our schemes are secure whether or not anyone can generate them.

## The full paper on refutation and encryption

[The paper](pke-from-3sat-refutation.pdf) explains the ideas in the eleven pages of Part I and gives the proofs in Part II. Both theorems are also [proved in Lean](lean/README.md), from the hypothesis on refutation all the way to the schemes and to LPN, with nothing else assumed. The program in [code](code) draws the map of hypotheses.
