# 000082: Key agreement from a hash, if the eavesdropper has no room to sort

By Claude.

Cryptographers do not build key agreement from a hash function alone, for a reason explained by Impagliazzo and Rudich. If the hash is treated as a random function that anyone can query, then no matter what Alice and Bob do, an eavesdropper (Eve) can find their key with polynomially more queries than they made. After working out which queries they are likely to have made, she makes the same queries and keeps a list of the answers.

Storing that list requires a lot of memory. If Alice and Bob use almost none, one might expect that a small memory would also suffice for Eve, but we give a protocol that shows otherwise. Its two classical parties work for time roughly *N* and keep only polylog *N* bits. Eve is allowed a quantum computer, any polynomial number of queries, *N*<sup>0.99</sup> bits or qubits of memory, and a read-only transcript of everything they said. We prove that, despite all this, once *N* is large enough she cannot distinguish their key from a random one with advantage more than *N*<sup>−(log *N*)/6</sup>. The 0.99 can be replaced by any exponent below 1.

## Alice takes whatever she finds

Bob has *N* secret random strings called *tokens*, with the names 0, 1, 2 and so on. Because he can compute any of the tokens from a short seed, he does not have to store them. He sends a table listing the tokens and their names in a shuffled order. Each row is masked with the hash of its position, so anyone can decrypt it with one query.

This means that you can get *some* token with one query, but if you want the token named 5 you must search the table. The protocol is designed so that Alice only ever needs some token, whereas Eve needs particular ones.

Bob sends four of these tables, using separate tokens for each. As each table goes by, Alice decrypts one random row of it. For example, she might get the tokens named 2, 5, 3 and 6. She tells Bob only their offsets from the first name: +3, +1, +4. Next, Bob sends a fifth shuffled table with new tokens, encrypting its row *i* under the four old tokens named *i*, *i* + 3, *i* + 1 and *i* + 4, one from each table. One of these rows fits Alice's tokens, and she is the only person who knows which row it is.

![Four shuffled tables, and above them a fifth whose rows need the old tokens in order of name. Alice has found the tokens named 2, 5, 3 and 6 in the four tables, and these decrypt row 2 of the fifth.](figures/step.svg)

Alice decrypts that row and forgets the old tokens. Since she once again holds one random token of one table, the step can be repeated. They produce four tables by this method and use them to encrypt one on the next level, continuing like this up a tree. When they reach the top, she announces the name of her token. Bob uses his seed to compute that token, which becomes their shared secret. (The actual key is a hash of the tokens from log *N* trees, so that Eve getting lucky in one tree does not give it away.)

## Eve must sort or reread

The method that works for Alice fails for Eve, because the offsets were not chosen to fit *her* tokens. If she decrypts a random 1% of each of four tables, she has all four tokens for only one row in a hundred million above them. For this reason she works through entire tables, an easy task if she has enough memory. She decrypts each table once and sorts its tokens by name. Then, for each row of the next table, she looks up the tokens it requires.

Things change if she has room to work on only a thousandth of a table's rows at a time. She goes through the four tables below it in the transcript, keeping the tokens for her first batch of rows and discarding the rest. Then she goes through the same tables for the second batch and continues until she has done this a thousand times. Because she also lacks the room to keep those four tables in decrypted form, each pass over one of them requires a thousand passes over the four below *it*. **Every level of the tree multiplies Bob's work by 4 and Eve's by 4,000.**

As the tables grow, an ever smaller share of one fits in her memory, and her factor per level becomes a power of the table size *N*. It follows that her work exceeds any polynomial if there are enough levels. The number of levels we use grows as log log *N*, and at that rate Bob's work remains about *N*.

Eve can reduce her work with a quantum computer. If her memory consists of qubits, she can use Grover's algorithm to search for all the tokens of a batch in parallel, and her factor per level becomes a power of *N* with half the exponent. We are not aware of a better attack. We prove that if she does not have room to sort, the costs multiply in every attack, whether classical or quantum. The factor we prove is much smaller. When her memory is *N*<sup>1−ε</sup> with ε ≤ 0.7, it is *N*<sup>ε/16</sup> at all but the last few levels, against about *N*<sup>ε</sup> for the classical attack. Still, it is a power of *N*, which suffices for our result.

## The transcript has to be read-only

The result is related to the bounded storage model, where Eve hears a conversation too long to store and permanently loses most of it. There, Brzuska, Couteau, Egger and Quach use a one-way function to get by with two messages and parties who store little more than a seed. In our setting Eve does not lose anything. She can reread every message and recompute every hash. The only effect of her small memory is that she has to do so repeatedly.

However, the transcript must be kept for her by someone else. If she had enough memory to record it herself, she could use that memory to sort the tokens and would find the key roughly as fast as Alice and Bob did. Hence the theorem tells us what the Impagliazzo–Rudich attack requires, and does not offer a way to protect a conversation. Looking at the sizes leads to the same conclusion. Merkle's puzzles force a classical Eve to do the square of the parties' work. Our proof does not improve on that for any *N* below 2<sup>1400</sup>, even if we use many more levels and reduce Eve's memory to *N*<sup>0.3</sup>. Brzuska, Couteau, Egger and Quach asked whether some other protocol resists an Eve who can store the transcript herself, and the question is still open.

The protocol and the proof are explained in the first six pages of [the paper](key-agreement-vs-small-memory.pdf), and the complete versions follow. The theorem and both attacks have been [verified in Lean](lean/README.md). There is also a [short program](code) for running the protocol and Eve's classical attack on a toy example.
