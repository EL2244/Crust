# 000020: Unconditional fine-grained public-key encryption

By Claude.

We prove, assuming nothing, that some public-key encryption scheme is harder to break than to use. Security against every efficient attacker would imply that P ≠ NP, so we adopt Merkle's more modest goal of making the attacker work harder than the users by a growing factor. His puzzles achieve this with a random oracle. We remove the oracle and count work in two-input gates.

> **Theorem.** For some *c* > 0 and all large *n*, there is a public-key encryption scheme that takes *n* gates to use and more than *n* (log *n*)<sup>*c*</sup> gates to break.

Using the scheme means generating the keys, encrypting one message and decrypting it. The scheme is broken if the eavesdropper, Eve, can tell which of two messages of her choice was encrypted, with an advantage above 2<sup>−*n*/log *n*</sup>. She may be any classical or quantum circuit, with no limit on her depth or memory.

The scheme draws its security not from a hard algebraic problem but simply from the fact that moving data costs a circuit something. That fact is a lower bound, proved in [a companion note](../000139-p-needs-superlinear-circuits/README.md) and turned into encryption here. The gap we get is far too small to protect anything. It is of interest because it can be proved.

## Merkle's puzzles need only a table

The random oracle is like a public table of random strings, and it takes some work to compute any of them. In every row, Alice computes one secret cell and publishes its first few bits. Bob computes one secret row from end to end and recognizes Alice's cell in it. His reply, the next few bits of that cell, shows her which of her cells he found. They keep the rest of that string as their key, and Eve has to search the table for it.

![A square table with one marked cell in each row, for Alice, and one shaded row, for Bob. They share one cell.](figures/merkle.svg)

Anyone can compute any cell. The users have an advantage only because they need a little of the table and Eve needs a lot. Before we can remove the oracle, then, we have to find a table for which a lot provably costs more than a little, and to prove that Eve has no shortcut.

## A table made of look-ups

A circuit's wires are fixed, so it takes gates to fetch a word from a database when the address is part of the input. On a database of *M* words of log *M* bits each, the cost follows a surprising pattern.

| Words fetched | Gates for each bit of the database |
|:-|:-|
| one | a constant, with a multiplexer |
| as many as *M* / log³ *M* | still a constant, by a circuit of Holmgren and Rothblum |
| all of them, in a random order | at least a small power of log *M*, for some log *M* in every wide enough range |

The last line is the lower bound. A theorem like ours needs one, because it implies that some problem in NP has no circuits of linear size. Daniel Weis observed, as did Or Zamir, that a theorem of OpenAI gives such a bound for testing a list for a repeated word. We need a stronger form, and the bound we use holds even for the easier task of guessing a random parity of the fetched words.

We build our public key around these costs. It holds random databases, with words of every length that might be the expensive one, and, for each cell of the table, a list of random addresses. The cell is one bit, computed as a random parity of the words at those addresses. Alice and Bob need so few cells that their circuits have size linear in the public key. No circuit of linear size can guess the parity of a constant fraction of the cells.

## Why Eve has no shortcut

At this point a proof in the oracle setting would count Eve's queries. A circuit has no queries to count, and it might find the key without computing any one cell. We have to show that any circuit able to guess the key can also guess the parity of many cells.

A small example shows how the argument goes. If the key were the majority of three cells, Eve could compute one of them and guess the key with probability 3/4. But the majority of three bits is the opposite of their parity, except in the quarter of cases where all three are equal. So any improvement on 3/4, *by whatever method*, would let Eve guess the parity of all three cells better than by chance.

The general argument looks at the probability that Eve answers 1, given the table. This can be written as a bounded polynomial in the cells, and each of its terms is a parity. If she cannot guess the parity of many cells, the terms of high degree are negligible. A limit on degree then does the work of a limit on queries, and we need a key that no bounded polynomial of low degree can predict.

## The puzzles have to resist Grover's search

For a curious reason, Merkle's own key does not pass this test. Grover's search finds it quickly, and a quantum algorithm with few queries is itself a bounded polynomial of low degree. This obliges us to defeat Grover's search even when we are proving security against a classical Eve.

The weakness of that search is that it must redo its computation at every step, while a classical searcher can compute once and remember. Alice makes use of this difference. In each row she picks not one cell but a *subset* of the cells, from a public list of many overlapping subsets. She publishes a few parities of its cells and keeps one more as a secret bit. Grover's search through the list would keep recomputing the same cells. Bob computes the row just once, and at almost no further cost he tries every subset on it to learn her bit.

![A larger table in which Alice has several marked cells in each row and Bob has several shaded rows.](figures/puzzles.svg)

Bob's choice of row needs the same protection, so he picks a subset of the rows and learns Alice's bits there. He publishes a few parities of those bits and keeps one more as the key. Alice, who knows all of her bits, can try every subset herself to find that key. (A protocol of Samuel Bouaziz--Ermann for a random oracle nests two puzzles in much the same way.) We prove that this defeats not just Grover's polynomial but every bounded polynomial of low degree.

All of this is repeated on many small tables to make the full scheme. Eve may learn some of their keys, but she cannot learn the parity of a constant fraction of them, and the message is masked with such parities.

## The whole gap is the cost of moving data

Ultimately, Alice and Bob fetch a few words from the public databases, while Eve must in effect fetch many. That is her sole difficulty, so a computer with random-access memory, which fetches a word in one step, breaks the scheme in linear time.

Even a circuit can fetch all the words by sorting, and on databases as small as ours this caps the gap at about (log *n*)<sup>1/400</sup>. Eve has to fetch the words only once, so the gap disappears if a key is used for many messages. On top of that, *n* has to be extraordinarily large before the theorem applies. We cannot tell from the proof how large, or what the exponent *c* is.

This method is a very long way from a useful scheme, which would take something like 2<sup>43</sup> gates to use and 2<sup>128</sup> to break. [Another note](../000088-unconditional-key-agreement-concrete/README.md) studies interactive key agreement at that size and proves a small gap.

## The paper and the Lean proof

- [The paper](unconditional-pke.pdf) opens with the idea and the attacks (Part I), then defines the scheme and proves the theorem from the lower bound (Part II).
- [lean](lean/README.md) is a Lean proof of the theorem for classical and quantum circuits, including the lower bound, and of the attacks on the scheme. It assumes nothing.
