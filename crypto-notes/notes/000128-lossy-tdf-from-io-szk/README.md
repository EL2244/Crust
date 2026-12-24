# 000128: Lossy trapdoor functions from obfuscation and worst-case hardness

By Claude.

The public keys of a *lossy trapdoor function* come in two types that cannot be distinguished from each other. An injective key describes a one-to-one function that can be inverted with a secret trapdoor. The function described by a lossy key discards most of its input. Peikert and Waters constructed lossy trapdoor functions from algebraic assumptions and used them to obtain collision-resistant hashing, oblivious transfer and much else.

Program obfuscation immediately suggests a construction. We publish an obfuscated program that applies a pseudorandom permutation, pads with zeros, and applies a second permutation. The keys of the two permutations are the trapdoor. For a lossy key, the program also deletes most of the bits in between.

![The two programs. Both permute the input, pad it with zeros and permute again. The lossy one keeps only a few bits after the first permutation.](figures/keys.svg)

As for security, an attacker could distinguish the two keys if it could estimate the entropy of a program's output. Like graph isomorphism and some lattice problems, this estimation problem is in SZK, the class of problems with statistical zero-knowledge proofs. It follows that no lossy function can exist unless SZK is hard. Bitansky, Degwekar and Vaikuntanathan showed that the usual, black-box proofs cannot derive this hardness from *indistinguishability obfuscation* (the standard notion of obfuscation). Ilango and Lombardi built a lossy function, without a trapdoor, from obfuscation and the worst-case hardness of recognizing very lossy circuits, and asked how that problem relates to zero knowledge. We prove that hardness of SZK is the only thing missing.

> **Theorem.** Assume perfectly correct indistinguishability obfuscation and one-way functions, both subexponentially secure, and use the pseudorandom permutations of Shmueli and Zhandry. Then the construction is secure if and only if SZK is hard in the worst case. A lossy key may delete all but $n^\varepsilon$ of the $n$ bits, for any constant $\varepsilon > 0$.

Worst-case hardness is a mild assumption. Although some problem in SZK must have hard instances, we are not required to know which problem it is or how to generate them.

## A special case: one-to-one or two-to-one?

We begin with a lossy key that deletes only one bit, and with only one problem from SZK. In this problem we are given a circuit $f$ that is either one-to-one or exactly two-to-one, and the task is to decide which.

We place $f$ between the two permutations and obfuscate the result. If $f$ is viewed as its truth table, then the first permutation rearranges the entries and the second renames the values. These operations can transform any two-to-one table into 0, 0, 1, 1, 2, 2, …, the table of "delete the last bit". For this reason we expect the program to be indistinguishable from a lossy key when $f$ is two-to-one, and from an injective key when $f$ is one-to-one. By distinguishing the keys, an attacker would then solve the problem for every $f$.

This is more than the obfuscator guarantees, as it hides the difference between circuits only when they compute the same function. However, Shmueli and Zhandry showed that, with their permutations and subexponential security, swapping two entries of the table or renaming one value is undetectable. Long enough keys even allow them to take exponentially many of these steps, as many as we need to sort the entire table of $f$ one swap at a time.

Unfortunately, every half-sorted table must be computed by a small circuit in order to fit into the obfuscated program. Half way through an ordinary sort, a table is an exponentially large mess.

## Sort into a blank row

If the table has a second row that is entirely blank, we can move the entries into it in increasing order, renaming the values 0, 1, 2, … as they come.

![The table 65, 17, 88, 17, 42, 88, 65, 42 is sorted into a blank row. Half way, the 17s and 42s are gone from the upper row, and the lower row begins 0, 0, 1, 1. At the end, the upper row is blank and the lower row is 0, 0, 1, 1, 2, 2, 3, 3.](figures/sort.svg)

Sorting this way never creates a mess. At every stage the upper row is $f$, with everything below a threshold blanked out. The lower row is the fixed pattern 0, 0, 1, 1, …, cut off at some point. Because the threshold and the cutoff are just two short numbers, a small circuit for the table exists, even though the numbers may be hard to find. The existence of this circuit suffices for the proof; the sort is never actually run.

To get the blank row, we first repeat $f$ in exponentially many rows. When there are this many, an argument of Sahai and Waters shows that one secret row can be blanked without the change being detected. We use that row to sort all the others in turn.

## Reducing all of SZK to the special case

The other half of the proof shows that, with obfuscation, an algorithm for this one problem would solve all of SZK. This part also uses sorting, except that the circuits to be sorted are arbitrary. Our sorted table was so simple because every value occurred exactly twice. The values of an arbitrary circuit can have exponentially many different frequencies, and even the fully sorted table may not have a small circuit.

We deal with this by first multiplying each frequency by a random weight. The weights blur the frequencies, so that the values form polynomially many classes and are interchangeable within each class. After sorting, only a short list of the class sizes remains.

## Consequences for hashing and signatures, and the theorem's limits

Given the same obfuscator and one-way functions, worst-case hardness of SZK now implies its average-case hardness as well as collision-resistant hashing. If all this holds against quantum attackers, it also replaces learning with errors in Shmueli and Zhandry's *one-shot signatures*. In that scheme, after a trusted setup, anyone can create a quantum key that can sign only once.

"Hard in the worst case" means here that polynomial-size circuits fail at every large instance size. Similarly, the security we obtain is against polynomial-size attackers. The proof has exponentially many steps, and we do not know whether a polynomially secure obfuscator would be sufficient. These results are also not practical. Although the theorem identifies what is required for lossiness, the algebraic constructions remain the way to achieve it.

An account of the sort and the weights can be found in Part I (ten pages) of [the paper](lossy-tdf-from-io-szk.pdf). The proofs follow in Part II. The theorem and its consequences are also proved in [Lean](lean/README.md), with variants of Shmueli and Zhandry's permutations and signature scheme.
