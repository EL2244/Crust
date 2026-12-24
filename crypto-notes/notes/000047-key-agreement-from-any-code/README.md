# 000047: Key agreement from any one hard code

By Claude.

A *mask* permutes the columns of a linear code at random and multiplies each by a random nonzero scalar. Undoing the mask, given a code and a masked copy of it, is the *code equivalence* problem. [Walking Out of Minicrypt](../000019-walking-out-of-minicrypt/README.md) gets key agreement from this problem, assuming it is hard for random codes. Random codes could turn out to be easy, though, while special ones stay hard. That already seems to be the case over the binary field, where random codes are easy to unmask but many codes contained in their own duals seem hard. We show that any hard code can take the place of random codes.

> Every code of length *n* ≥ 2, over a prime field with *p* > *n* elements, defines a key agreement protocol. An eavesdropper who breaks it can unmask any copy of that code by solving one instance of graph isomorphism.

The theorem is proved in Lean. By Babai's algorithm, graph isomorphism is solvable in quasi-polynomial time, so any code that is hard beyond quasi-polynomial in *p* defines a secure protocol. The protocol takes time polynomial in *p*, but its size rules out any practical use: our bound on the number of codes sent for one key bit is about (*np*)<sup>41</sup>.

Our method, taken from Walking Out of Minicrypt, is to make a key out of a *staircase*. A staircase is a series of ways to write a bit, joined by small steps that Alice and Bob can take together. The bit is hidden from everyone at the top, but anybody can read it at the bottom. (The key comes from Bob's private choices on the way down. He stops at a random step and guesses the bit, and his guesses beat chance only in the runs that stop at the top, where the bit is hidden from Eve.) The question is how to find a staircase in a code we know nothing about.

**A hard code seems to have symmetries that it cannot have, and the proof that it cannot have them is the staircase we need.**

## The top: false symmetries

Suppose we paint one column and then mask the code. The paint travels with the column, but can the eavesdropper, Eve, tell whether we painted column 1 or column 2?

She certainly cannot if some *symmetry* of the code (a mask that leaves it unchanged) takes column 1 to column 2. Most codes lack such a symmetry. But if Eve cannot tell anyway, then for all she knows the code has one. This *false symmetry* hides a bit from her as effectively as a real one would. Alice just paints column 1 to write 0, or column 2 to write 1.

A hard code must leave Eve confused. Recognizing every column would let her unmask a copy one column at a time. A smarter attack is to paint *pairs* of columns and record, on an edge of a graph, what she can recognize about each pair. If her graph is detailed enough to determine the code, she also draws it for the masked copy and finds the mask by graph isomorphism. This follows an attack of Bardet, Otmani and Saeed-Taha, who draw such a graph from a projection onto the code.

For the code to be hard, then, Eve's graph must be too blurred to determine it. Without knowing which pairs Eve confuses, Alice can nonetheless split her bit into shares, one for every two pairs, so as to hide it from any Eve whose graph is too blurred: for such an Eve, some change to the shares she cannot read flips the bit without altering anything she can read. This way of writing the bit is the top of the staircase.

## The steps: a proof that they are false

What if the symmetries Eve seems to see were all real? Take a square matrix that projects all vectors onto the code, and average it over those symmetries. Any two pairs of columns that Eve confuses have equal entries in the average, so the average is as blurred as her graph. Yet it is still a projection onto the code, and such a projection determines the code. Her graph would be detailed enough after all, contradicting the hardness of the code.

This one argument is valid for every code, and averaging one column at a time breaks it into small steps. Written out, it is a long list of lines, each about the symmetries that leave more columns in place. To write her bit behind those symmetries, Alice paints as before and also labels the fixed columns with their original numbers. By the last line every column is fixed, so the mask has nothing left to hide.

![Masked copies of a code with a painted pair of columns. At the top of the staircase no column is numbered, and Eve cannot tell which pair is painted. Each later stage numbers one more column. At the bottom all are numbered, and anyone can tell.](figures/stairs.svg)

These lines are the stairs. For each rule of inference that leads from one to the next, the parties have a short exchange of masked codes, and in doing so they run the proof as their conversation. We need *p* > *n* here because an average may divide by any number up to *n*.

## Which fields and codes qualify

Averaging can fail over a fixed field, such as the binary one. There we run other proofs, which give two weaker theorems. Under hardness beyond quasi-polynomial, a secure protocol still exists, but it takes quasi-polynomial time and we do not know how to find it from the code. Under exponential hardness, there is an explicit protocol. In both cases the lengths must be astronomically large.

The code must be hard even if the attacker has studied it in advance. A random code of constant rate over a large field seems to qualify, as long as *p* is polynomial in *n*, but any code that its designer can unmask is excluded. Someone also has to supply the code. If code equivalence is hard only in the worst case, each attacker might fail on a different code, in which case our method gives only a different protocol for each eavesdropper.

## The paper and the formal proof

- [The paper](key-agreement-from-any-code.pdf). Read the eight pages of Part I for the ideas and the rest for the proofs.
- [lean](lean) formalizes the main theorem and both theorems for fixed fields. It takes published results of Babai, Luks and Maróti as given.
