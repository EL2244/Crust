# 000086: Impagliazzo–Rudich holds with one quantum party

By Claude.

A server with a quantum computer is talking over an ordinary network to your phone, which has none. If a hash function is their only cryptographic tool, can they agree on a secret key?

Two classical machines cannot, if we model the hash as a random oracle, which is a huge table of random values, and put no limit on the eavesdropper's computing time. Impagliazzo and Rudich showed that in this model she finds the key after reading only polynomially many entries. But the server gains real power from being able to query the table in superposition. Yamakawa and Zhandry have used a random oracle alone to build a puzzle that the server can solve and the phone can only check.

We show that this power does not give key agreement. **As long as one party is classical, an eavesdropper with polynomially many classical queries finds the key almost as often as the parties agree on it.** That rules out building such a protocol from one-way functions in a black-box way. Austrin and coauthors, who proved this for protocols that never fail, asked what happens when a protocol sometimes fails, as quantum algorithms tend to. Kitagawa, Nishimaki, Villányi and Yamakawa answered them for constant-round conversations. Our eavesdropper copes with long conversations in an odd way, by deliberately falsifying some of the entries she reads.

## Finding the key through independence

The server will be Alice, the phone Bob and the eavesdropper Eve. Eve takes notes, and she wants enough in them that Alice and Bob are independent given the notes. If she gets that far, she can draw a Bob at random from those who fit the notes, and his key will match Alice's as often as the real Bob's does. This is true of any notes that make the parties independent, even if they omit things she knows.

No independence is lost through the messages, because Eve overhears them. It is lost when both parties have seen the same entry of the table. This leads Eve to borrow an idea from the classical attack. She goes through the conversation and reads every entry that Bob has a noticeable chance of having read or of reading next. The parties should have nothing in common elsewhere in the table:

> It is as if Alice had been querying a table of her own, Bob had an independent short list of entries, and the real table were hers with his list pasted over it.

The claim to be proved is that this picture stays nearly true through every step. That is easy for steps taken by the parties. For example, Alice cannot guess where Bob's remaining entries are, so even a query in superposition barely touches them.

## Two stars

The proof gets hard when it is Eve's turn to read. Suppose some rare value (call it a star) occurs once in Alice's table, at a place Alice knows, and once in Bob's list. The two places are independent, as they should be in the picture. Eve then searches the real table for Bob's star and finds two. According to the picture, once we know which star is Alice's, the other must be Bob's. That ends the independence and blocks the next step of the proof.

The classical proof avoids this by arguing directly about the entries that both parties have queried. A quantum Alice can touch the whole table with one query, so in her case that reasoning is meaningless.

## A thousand stars

Eve therefore prepares for her search. She invents a crowd of *decoy* Bobs and pastes their lists over the table too, with the result visible only to her. If she has added 999 decoys, the search turns up 1,001 stars. She writes down where the stars are without noting which ones she pasted. Given these notes, Alice's star does almost nothing to narrow down Bob's, which could be any of the other thousand.

![Alice's table and Bob's list each hold one star. Without decoys Eve reads two stars, so Alice's determines Bob's. With decoys she reads many, and Bob's could be any but one.](figures/decoys.svg)

This can be refined to work against anything Alice may have been doing. The decoys have the same distribution as the real Bob and are treated like him in the notes, so Alice knows as much about each of them as about him. Yet in *n* queries, even quantum ones, she collects only about *n* entries' worth of information on the places Eve searches. The proof divides this information among the crowd, and Bob's share is tiny when there are many more than *n* decoys.

Admittedly, Eve is now attacking the wrong table, but she does not add decoys until Bob's remaining entries are hard to guess. By then the decoys' entries are just as hard to guess, so the parties miss them with the few queries they make. If her table had replaced the real one, the rest of the protocol would have gone almost the same way.

Noise cannot improve Eve's best guess, and it is not ruled out here that she would succeed without it. The decoys are there for the sake of the proof. They give her the freedom to search as widely as necessary after every message, and they keep the picture nearly true to the end of a long conversation.

## What a quantum party might still gain

Eve makes about *n*<sup>13</sup> queries to attack a protocol that has *n* steps of one query each. That count hides a factor for the length of the table's entries, and about *n*<sup>14</sup> queries are enough however long they are. The best attack on two classical parties makes only *n*<sup>2</sup>, the number that Merkle's puzzles force. Some increase is unavoidable, because Alice can speed up Merkle's puzzles with Grover's search and force *n*<sup>3</sup> classical queries. This leaves a chance that a quantum server could give a polynomial gap wide enough to be useful, although against a quantum Eve no known protocol gets above *n*<sup>2</sup>.

A decoy is a short list of entries, so our method depends on having a classical party to imitate. When both parties are quantum and send just one message each, [a different attack](../000087-pke-from-ro-needs-quantum-key/README.md) succeeds with polynomially many quantum queries. The question remains open for two quantum parties who talk at length and may sometimes fail.

You can read how the attack works in Part I of [the paper](impagliazzo-rudich-one-quantum-party.pdf) and find its proof in Part II. The attack, the black-box separation and the lower bound of *n*<sup>3</sup> also have [Lean proofs](lean).
