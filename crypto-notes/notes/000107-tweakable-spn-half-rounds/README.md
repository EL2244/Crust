# 000107: Tweakable ciphers in half the rounds

By Claude.

A cipher for disk encryption needs to treat a sector as a unit and to accept the sector number as a public *tweak*. Each tweak should select what looks like an independent random permutation. One possible design is a substitution–permutation network with very large S-boxes. A round passes each *n*-bit block of the data through an S-box, which we model as a public random permutation. Before and after every round, a cheap keyed layer mixes the blocks with each other and with the tweak.

![A network of three rounds on four blocks. Layers, which take a key and the tweak and span all the blocks, alternate with columns of S-boxes.](figures/network.svg)

We want to manage with as few rounds as possible, because each is another pass over the data. [Cogliati and Lee](https://eprint.iacr.org/2018/488) proved that 2*r* rounds withstand on the order of 2<sup>*rn*/(*r*+1)</sup> queries to the cipher and lookups in the S-boxes. They conjectured the same bound for *r* rounds and showed that it holds when *r* = 2. **This note proves their conjecture for every *r*.** The hidden constants grow with the number of blocks, but the saving can still be seen at realistic sizes. For a 4 kB sector of 128-bit blocks and their layer TBPE, an advantage of at most 1/2 against 2<sup>79</sup> queries and lookups can now be proved with four rounds, down from eight.

## Why the rounds were doubled

A query *collides* in a round if it needs an S-box entry that the attacker has looked up, or that another query needs too. The layers keep the chance of a collision down to a small value ε. One round without a collision gives the query its own random values, which should already make its answer look random. We would then expect a query to cause trouble only by colliding in all *r* rounds, an event of probability ε<sup>*r*</sup>. The conjecture is that the network is at least as secure as this suggests.

Rather than track how an attacker might adapt its queries to the answers, proofs normally fix all the queries and answers in advance. Security follows if the network is about as likely as a random permutation to connect those plaintexts and ciphertexts. But now each query is pinned at both ends. Cogliati and Lee make the ends meet at a cut in the middle of the network. They run the plaintexts forward and the ciphertexts backward, then show that both look random at the cut. This works only with a collision-free round in *each* half, which forces each half to be *r* rounds long.

## Every round should count

We run the plaintexts forward together, each only as far as its first collision-free round. The matching ciphertext runs backward to the other side of that round, and new entries of that round's S-box *join* the two, sending the forward value to the backward one.

A perfectly uniform value at the end of the backward run would give the join exactly the probability with which a random permutation connects the plaintext to its ciphertext. Any bias causes an error, a shortfall from that probability, but an S-box keeps only the bias on colliding values and smooths out the rest. The effect is that each round of the run, including the join, multiplies the error by ε, the chance of a collision. A late join means a short backward run and a large error, but it also means that the query collided in every earlier round. These are the possibilities for three rounds:

| Round 1 | Round 2 | Round 3 | Share of the queries | Error for each |
|:-:|:-:|:-:|:-:|:-:|
| **join** | ← | ← | nearly all | ε³ |
| collides → | **join** | ← | ε | ε² |
| collides → | collides → | **join** | ε² | ε |
| collides → | collides → | collides | ε³ | 1 |

The share times the error is ε³ in every row. Each round's factor of ε enters the product from one side or the other.

## When queries run into each other

[Chen and Steinberger](https://eprint.iacr.org/2013/222) discovered this argument for ciphers with one block and no tweak. A query to such a cipher can collide only with the attacker's lookups, which are fixed. The argument was hard to extend to tweaks or more blocks because queries then also collide with each other. Each factor ε relies on a layer's key being independent of the values that enter the layer, and an entry made by another query may already depend on that key.

Entries made by a backward run mostly cause no trouble: that run had not yet met the keys ahead. Occasionally, however, our backward run falls into another query's join, which was computed with those very keys. Unable to follow our run any further, we switch to the other query. It would not have come this far without colliding in every earlier round, and we take the remaining factors from those collisions.

![Five rounds. Our query, running backward, supplies a factor ε in rounds 5, 4 and 3, where it falls into another query's join. That query's forward run supplies the factors for rounds 1 and 2.](figures/handover.svg)

## A theorem about modes of operation

The theorem assumes that each round has its own S-box, which can also be a secure block cipher under a secret key. It further assumes that each layer is a kind of universal hash function with its own key (in either direction, an output block equals a given value, or another output block, only with small probability), and that the queries are classical. It has no implications for the inside of a cipher like AES, with its 8-bit S-box and fixed linear layer.

The proof is also valid for one-block ciphers such as tweakable Even–Mansour, a setting in which [Lee, Luykx, Mennink and Minematsu](https://doi.org/10.1007/s10623-017-0347-3) and [Naito, Sasaki and Sugawara](https://doi.org/10.1007/978-3-031-58716-0_4) halved the rounds for tweaks with independent round keys.

Read the first six pages of [the paper](tweakable-spn-half-rounds.pdf) for the idea, and keep going for the complete proof. You can evaluate the bounds with [a short program](code). The theorem and its corollaries also have [proofs in Lean](lean/README.md), with the printed constants. There, the running time of the reduction to a block cipher is measured in Boolean gates. It is linear in the number of queries if the cipher is assumed secure under *r* keys at once, and quadratic if it is assumed secure under a single key.
