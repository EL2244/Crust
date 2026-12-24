# 000034: Three XORs without advice

By Claude.

Goldreich's one-way function computes each output from five bits of a secret with three XORs and an AND. Our note [Three XORs](../000018-pke-from-three-xors/README.md) builds public-key encryption from this function, on the assumption that no small *circuit* can invert it. The classic definition of a one-way function is weaker and says only that no polynomial-time *algorithm* can do so.

Circuits have *advice*, and algorithms do not. An algorithm is one program for all input lengths. A circuit is built for a single length, and facts about that length may be wired into it even if nobody knows how to find them. A hash function defined for every size, for example, has tiny circuits that print collisions, because each circuit can simply store the collision it prints. We are not aware of a comparable shortcut for Goldreich's function, but one is not ruled out here. Meanwhile, the proof in Three XORs uses advice throughout, so if someone broke the scheme, we would learn that inverting circuits exist but would not learn how to build them.

**This note bases an encryption scheme on the classic assumption alone. We show that any efficient algorithm that breaks the scheme can be made into an efficient algorithm that inverts the function.**

[Applebaum's survey](https://eprint.iacr.org/2015/165) uses the classic definition when it asks whether public-key encryption can be based on the one-wayness of such functions alone (Question 6.5). Except for parities with low noise, the schemes of [Applebaum, Barak and Wigderson](https://doi.org/10.1145/1806689.1806715) and their successors also assume that a planted trapdoor stays hidden. Our answer to the question is yes, with any fixed rule in place of three XORs and an AND, as long as a secret of $n$ bits has $n^{1+\varepsilon}$ outputs for some $\varepsilon > 0$. We keep the scheme from Three XORs and change only its constants. The new part is the reduction, which has to find its own advice.

## Finding advice with practice problems

A security proof goes through many steps like this one. "We turn an encryption of 0 into an encryption of 1 by a million small changes. An attacker who notices the difference must notice one of the changes a little. Take that change, and the luckiest values of all the other random choices." A circuit can have all this wired in.

An algorithm can find it by experiment. A one-way function is easy to compute, so the reduction can invent any number of practice problems with known answers. It tries out many random sets of choices and measures how well each set does on practice problems. It looks at the real problem only after settling on the best set.

This method is standard, but the reduction must be able to produce everything that goes into an experiment. Some objects that the proof in Three XORs relies on are only shown to exist. That was fine when a circuit could contain them. Now we have to make them, and there are two main cases.

## Computing the hidden products

Certain strings in the proof have to look random and yet secretly be short sums of products. They are made by running a pseudorandom generator, not by multiplying. A long argument shows that they can be rewritten as such sums, and the reduction has to do this rewriting for seeds that it has chosen itself.

Fortunately, brute force is fast enough. Everything the reduction needs from the argument fits in tables of polynomial size, so we list every entry. When the argument claims that one table is a sum of other tables from a particular class, we find those tables by Gaussian elimination. When it claims that a random choice is likely to work in every case, we make the choice and check every case.

## Which bit is the hard one?

The proof also needs one secret bit that cannot be guessed noticeably better than at random. With Goldreich's function we start from something weaker, a puzzle with many secret bits that are hard to find all together. Among these there must be some bit that is at least slightly hard to guess. By Yao's XOR lemma, the XOR of that bit over many independent puzzles is very hard to guess. The proof for circuits used only the existence of such a bit. Now we have to pose this problem ourselves, and we do not know which bit to take.

We cannot choose, so we take them all. Yao's hard-core bit for any one-way permutation works this way, and [Håstad, Impagliazzo, Levin and Luby](https://doi.org/10.1137/S0097539793244708) take them all to remove short advice from their pseudorandom generator. We draw the first bit from one group of puzzles, the second bit from another group, and so on, and then XOR all of them.

![Two grids, in which each column is a puzzle with four secret bits and the shaded bits are XORed. If we knew that bit 3 is hard, we would shade it in one group of puzzles. Without knowing, we take four groups, and shade a different bit in each.](figures/every-bit.svg)

Suppose that someone can guess this XOR with a small advantage over chance, and that we want to learn bit 3. We create the puzzles of the other groups ourselves, so we know what they contribute and can cancel it. We are left with a guess at the XOR of bit 3 over its group. Running the proof of the XOR lemma on practice problems turns that into an almost perfect guess at bit 3 of a single puzzle. Repeating this for each of the other bits lets us solve the whole puzzle.

## Encryption and obfuscation without advice

We obtain the same conclusions as Three XORs when the attackers are algorithms. These conclusions are encryption that resists chosen-ciphertext attacks and, if the function is subexponentially hard, indistinguishability obfuscation. Two further notes derive them from learning parity with noise, when the [equations are sparse](../000029-pke-from-noisy-3xor/README.md) or the [noise is low](../000022-io-from-lpn/README.md), and we also remove the advice from their proofs. The attackers we consider are classical algorithms, not quantum ones.

The schemes are still nowhere near small enough to run. We have checked the main theorems in Lean, both for Goldreich's function and for learning parity with noise. A few variants, listed [with the proofs](lean/README.md), are proved only on paper.

You can learn the method from the first four pages of [the paper](pke-from-three-xors-uniform.pdf). The rest is meant to be read beside the proofs for circuits, which it follows lemma by lemma.
