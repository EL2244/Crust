# 000083: Merkle's puzzles are optimal for ideal ciphers too

By Claude.

Merkle found a protocol for two strangers who want a shared secret but must talk in public, with a cipher as their only tool. Alice sends Bob *n* puzzles, encrypted under weak keys that can each be found in *n* trials. Bob cracks one at random. It contains a secret and a label, and he sends the label back. By now they have each used the cipher about *n* times. Eve hears everything, but she does not know which puzzle that label was in and has to use the cipher about *n*² times.

Can some other protocol widen this gap? If it were *n*⁴, a few billion encryptions would give 128-bit security. Barak and Mahmoody ([Journal of Cryptology, 2017](https://eprint.iacr.org/2008/032)) proved that *n*² is the limit for a *random oracle*, the ideal model of a hash function. The model of a block cipher is different. It is called the *ideal cipher* and has a random permutation for each key, which anyone can query in either direction. An ideal cipher with long blocks can be built from a random oracle, but carrying the attack across that construction raises its cost to a power, and our question is all about the exponent of *n*. We prove that this exponent is still 2.

> **If Alice and Bob each ask *n* queries to an ideal cipher, then with O(*n*²) queries Eve finds Bob's secret almost as often as Alice does.**

The number of messages, the number of keys and the block length can be anything.

## The attack on a hash function

If queries are the only cost, Alice and Bob cannot gain an advantage over Eve just by talking, because she hears the same messages. A random oracle, meanwhile, answers one query independently of another. So for Bob to know much more about Alice than Eve does, there must be a fair chance that Eve has missed a *common query*, one that both parties have asked.

Barak and Mahmoody's Eve therefore follows the conversation and asks every *heavy* query: every one that, as far as she can tell, Alice or Bob has asked with probability above 1/(100*n*). Suppose that she has every common query so far. Then at least one try in 100*n* finds one of the parties' 2*n* queries, on average, which keeps her to O(*n*²) tries. And when nothing heavy is left, Bob's next query has at most about a 1/(100*n*) chance of being her first miss. Over the whole conversation these chances add up to a few percent.

## A fraction of a common query

Think of a cipher as a table for each key, with an entry for each of the *N* possible blocks. Encrypting a block and decrypting its ciphertext read the same entry, so if Alice does one and Bob the other, that is a common query. The trouble is that *different* entries are correlated too. Suppose that blocks are single bits, and Alice encrypts 0 and Bob encrypts 1 under the same key. They have no common query, yet each knows exactly what the other got. In a larger table the effect is weaker, since Bob's answer rules out just one of *N* values for Alice's. But there are *n*² pairs of queries in which it can build up.

We count two different entries of the same table as **about 1/*N* of a common query**.

![An entry that Bob reads counts as 1 if Alice has read the same one. With a cipher it also counts as 1/N for each other entry of the same table. For N = 4 and for N = 16 the total is less than 2.](figures/overlap.svg)

Eve again asks the heavy queries. Say that Bob's next query goes to a table of *N* entries. An entry there that Eve has not read is not heavy, so Alice has read it with probability at most 1/(100*n*). Hence, on average, the fractions total at most

> *N* entries × probability 1/(100*n*) × 1/*N* each = 1/(100*n*).

The size of the table cancels in this product. Whether the correlations are few and strong, as in a small table, or many and weak, as in a large one, they matter no more than the chance of an ordinary common query. Eve has just one precaution to take. The unread part of a table behaves like a smaller table, so after reading half she reads the rest, at most doubling her work.

## A sharper attack, for hash functions as well

Suppose we want Eve to find Bob's secret as often as Alice does, less a small probability γ. Barak and Mahmoody's worst-case bound is O(*n*²/γ²) queries. We sharpen it to O(*n*²/γ) by having Eve grow more selective as her budget shrinks. A variant of Merkle's protocol shows the new worst-case bound to be optimal for small γ.

The same authors asked whether Eve could make her O(*n*²) queries in only O(*n*) parallel batches. For constant γ, we show how to do it with a factor log *n* more queries.

## The scope of the quadratic bound

The theorem counts only queries and takes them to be classical. Its subject is therefore the security a cipher can give as a black box. It is not an argument against protocols that depend on another hard problem or that [use the circuit inside the cipher](../000023-pke-from-shallow-ciphers/README.md).

Our Eve decrypts as well as encrypts, so permutations that nobody can invert have to be treated separately. For a single such permutation our bound is again O(*n*²), by a plan that goes back to a preliminary version of a paper by Barak and Mahmoody-Ghidary, which aimed at this bound: read the small tables, and charge for collisions in the others. Our lemma on planted collisions carries the plan through. The case of a large family of them, with about *n* entries each, is an open problem.

## The proofs, on paper and in Lean

- [The paper](merkle-optimal-ideal-cipher.pdf). Part I presents the ideas, among them the step from fractions of a common query to a bound on Eve's chance of failure. Part II proves the results.
- [lean](lean). Formal proofs of the paper's theorems, with their constants and with no unproved hypothesis. Its README lists where the formal proof differs from the paper.
