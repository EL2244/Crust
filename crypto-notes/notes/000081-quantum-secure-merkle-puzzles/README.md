# 000081: Merkle's quadratic gap survives quantum computers

By Claude.

A hash function is the only tool two strangers need to agree on a secret key in public, as Merkle showed in 1974. Alice and Bob compute about *n* hashes each, but Eve, listening to everything they say, has to compute about *n*². Though modest, the gap is achieved without number theory, codes or lattices, and Barak and Mahmoody proved it to be the best possible with an ideal hash.

Things change if Eve acquires a quantum computer and Alice and Bob keep their ordinary ones. Her task is a search, which Grover's algorithm completes in about *n* steps, so the gap disappears. Brassard, Belovs and their coauthors restored part of it with classical protocols that cost her nearly *n*<sup>3/2</sup>. Bouaziz–Ermann raised her cost to about *n*² by hiding one sum problem inside another. There Alice and Bob compute about *n* hashes, but solving the sum problems takes them far longer. In the version where their time is held to about *n*, her cost is about *n*<sup>4/3</sup>.

We restore the whole gap without the extra work. Our protocol has Alice and Bob send one message each and work for time about *n*. We prove that if the hash is a random function, every quantum eavesdropper must query it about *n*² times. (Throughout, "about" hides powers of log *n*.) Grover's algorithm gets its speed from trying fewer candidates, and we counter it by giving Eve a search where one candidate costs about as much to produce as all of them.

## All that Merkle needs is a better puzzle

Merkle's puzzle is played on a table of *n* hash values. The maker picks one entry and publishes half of it, keeping the other half as a key. This can be done with one hash. A solver looking for the key must treat every entry as a candidate, and it takes *n* hashes to try them all.

His protocol puts one puzzle inside another. Alice makes *n* puzzles, each on a separate table, and sends them to Bob. Their *n* keys form one more table. Alice knows all of it, but anyone else can read an entry only by solving one of her puzzles. Bob replies with a single puzzle made on this table of keys. The key of his puzzle is the shared secret.

Bob had just one entry to read, and hence just one of Alice's puzzles to solve. Alice searches a table she already has. Eve must search that same table, solving a puzzle at every step, for a cost of *n* × *n*. She can cut this to √*n* × √*n* with Grover's algorithm.

Our protocol is the same, except that both Alice and Bob use a different kind of puzzle. This puzzle still has about *n* candidates, and a solver can still list them all in time about *n*. The difference is that any computer takes about *n* steps to find even one of them. Because of this, a quantum Eve goes through about *n* steps on Bob's puzzle, with one of Alice's to solve at each step. Her cost is back to *n* × *n*.

## Candidates that are cheap only in bulk

The table for the new puzzle consists of several lists of *n* hash values, one at each leaf of a binary tree. Two neighboring lists make *n*² pairs. A pair survives if its XOR begins with a given string of log *n* bits, the *target*. About *n* pairs pass this test and form a list one level up. The new lists are merged by the same rule on the next log *n* bits, and the merging continues up to the root. The *n* or so survivors there are the candidates.

![Eight lists of hash values are merged in pairs, level by level, into one list of candidates at the root. Every list has about n elements. The maker's entries, one at each leaf, survive every merge.](figures/tree.svg)

The procedure above is Wagner's generalized birthday algorithm. Each merge is a sort, so it takes time about *n*. (For the sake of the proof, the real puzzle also mixes the entries' positions into the bits being compared.)

It is much less work to make a puzzle. You pick one entry at each leaf and publish targets chosen so that those entries survive all the way up. Then you hash the entries together and divide the result as before: half is published to mark the right candidate, and the other half is the key.

Now try to find a single candidate without doing all the work. If you have read 1% of two lists, only one of your entries in 100 has a known partner, so you know 0.01% of the list above them. Every level squares the fraction, and before long you know nothing.

A quantum computer can search among the entries you have *not* read for one with a known partner. Grover's algorithm finds one in about 10 tries, not 100. For the same effort, this speedup takes you from 0.01% of the list above to 0.1%. In general, the fraction is at best raised to the power 3/2 rather than squared. The collapse is slower, but it still happens. If the lists are a trillion long, here is how many elements you know in each:

| | Leaves | Level 1 | Level 2 | Level 3 | Level 4 | Level 5 |
|:-|-:|-:|-:|-:|-:|-:|
| All of the work | 10¹² | 10¹² | 10¹² | 10¹² | 10¹² | 10¹² |
| 1% of the work | 10¹⁰ | 10⁸ | 10⁴ | none | none | none |
| 1% with Grover, at best | 10¹⁰ | 10⁹ | 3 × 10⁷ | 2 × 10⁵ | 75 | none |

In a tree of five levels, you find a trillion candidates if you do all of the work, and none if you do 1% of it. In general a depth of order log log *n* is enough, and a tree of that depth has so few leaves that the puzzle stays cheap to make.

## Why no cleverer algorithm stops the collapse

Every quantum algorithm has to be accounted for, so the proof keeps a score. It awards Eve one point for an entry at a leaf, more for elements higher in the tree, and about *n* for a candidate. Under this scoring, each new hash value is a lottery ticket. We show that the most a quantum computer can do is take the square root of the odds, as Grover's algorithm does when it wins a one-in-a-million lottery with a thousand tickets.

The collapse makes the odds too long for the square root to help. Until her score is about *n*, an element worth a thousand points turns up at most once in a million tries, so even a quantum computer takes about a thousand tries to find it. She earns only about one point a query with any strategy, and one puzzle therefore costs her about *n* queries. A score of the same kind shows that a puzzle inside a puzzle costs about *n*².

## Too many hashes for practical use

Parties whose time is about *n* reach the largest possible exponent, but the key exchange is not practical. Even with an exactly quadratic gap, each party would compute 2<sup>64</sup> hashes for 128 bits of security. The logarithms and constants of our proof push this to 2<sup>91</sup> hashes with outputs of a few kilobytes, and Alice's message is correspondingly huge.

## The full proof and a toy version to run

[The paper](quantum-secure-merkle-puzzles.pdf) takes you through a worked example, the protocol and a self-contained proof of about seven pages. A [short program](code) runs the protocol at a toy size. The paper's theorems, running times included, are also proved in [Lean](lean), with the same constants and no assumptions. So is the fact that no two-message protocol of this kind, with keys as long as the hash outputs, beats the exponent 2. That part uses the proof of Barak and Mahmoody's theorem from a [companion note](../000083-merkle-optimal-ideal-cipher/README.md).
