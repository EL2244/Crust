# 000111: Grover's search is almost optimal against iterated Even–Mansour

By Claude.

About 2<sup>*n*/2</sup> steps of Grover's algorithm will find an *n*-bit key, and in sizing symmetric keys we trust that a quantum computer has no faster method. That is provably true for an ideal cipher, where every key selects an unrelated random permutation. But the keys of a real cipher all share the same public rounds, so from one look at a round we learn something about all the keys at once.

The standard model of that sharing is the *iterated Even–Mansour* cipher. To encrypt an *n*-bit block, XOR in the key, apply a public random permutation, XOR in the key again, and continue with a new permutation in every round. The sharing destroys security when there is just one round: if the cipher can be queried in superposition, Simon's algorithm finds the key with about *n* queries.

**We prove that no attack on eleven rounds can reduce Grover's number of queries by more than a factor of order *n*<sup>3/2</sup>.** That includes attackers who are only trying to tell the cipher from random, and who may query everything adaptively, in both directions and in superposition. If their queries to the cipher itself must be classical, five rounds are enough.

## Making a lie come true

Say we give the attacker a false cipher and then, behind its back, alter the public permutations until they actually compute that cipher. If the alterations can be made reversibly and agree with everything the attacker has looked up, then it cannot tell the false cipher from the true one.

The smallest lie exchanges the ciphertexts of two plaintexts. It comes true if we follow the two encryptions side by side and cross them over in any one round. We call the crossing a *swap*.

![Two encryptions pass side by side through three rounds. Crossing them in the first, second or third round, the swaps A, B and C, exchanges the two ciphertexts in the same way.](figures/swaps.svg)

Faced with a classical attacker, we do the swap in a round where it has not seen these two encryptions. But a quantum attacker can look at every round with a single query, in superposition. Some rounds go unseen in each branch of its computation, and the unseen rounds vary from branch to branch. We cannot measure which ones they are, because that would alert the attacker.

## A majority vote among the rounds

Rather than measure, we put the permutations themselves in superposition and apply a superposition of swaps. In the case of three rounds, with swaps A, B and C, we apply

> **(A + B + C − ABC) / 2.**

Evaluated on three numbers, each +1 or −1, this formula returns their majority. Read as an operation on the permutations, it meets all our requirements.

- **It is reversible.** The swaps commute and each undoes itself, so they behave like signs, and the majority of signs is again a sign.
- **It makes the lie true.** In each of the four terms, the two encryptions cross an odd number of times.
- **It avoids the round the attacker has seen.** A branch that has seen only the first round cannot tell B from C, since their effect on the cipher is identical. That justifies setting C = B in the formula. Then ABC = A, the A's cancel, and only B is left. The same argument covers the other rounds.

One operation thus manages to swap in an unseen round in every branch, and it never learns which round that is. It keeps working when more rounds take part in the vote, provided most of them are unseen. To keep the swapped pairs independent of the key and the permutations, the proof cuts the cipher into two segments, and each segment carries out its share of the lie by its own vote. That is where the eleven rounds come from. With classical queries to the cipher, no cut is needed, and a vote among three of five rounds suffices.

## Only guessing the key upsets the vote

A random cipher differs from the true one by a very large number of exchanges, each of which is put to a vote. Before it can upset the vote on a pair of encryptions, the attacker must find those encryptions in several rounds, without knowing the key that links each round to the next. It seldom manages this by luck. It does succeed if it guesses the key and follows an encryption through, but then it is running Grover's search.

The rest of the proof shows that the attacker cannot make guesses in bulk, at least within the 2<sup>*n*/2</sup> queries of Grover's search. On average, a query up to that point counts for at most about *n*<sup>3</sup> guesses. After the square root in Grover's search, that becomes the factor *n*<sup>3/2</sup>.

## Caveats on block size, round count and real ciphers

We have proved an asymptotic theorem, with constants too large to be useful at the block sizes found in practice. We do get a concrete bound from the same vote if every round has its own key, in which case the overall key is much too long to search and the benchmark is instead the 2<sup>*n*</sup> entries of the codebook. When eleven of these rounds act on 128-bit blocks, the advantage of an attacker making 2<sup>72</sup> queries is below 1/3.

We take eleven rounds for the sake of the proof, and for all we know the result is true with two. For two rounds with independent keys, Alagic, Carolan, Majenz and Tokat prove security up to about 2<sup>*n*/3</sup> superposition queries. But if the rounds share one permutation as well as one key, a known attack with superposition queries breaks any number of them. The theorem also does not cover real round functions, which have structure.

Read the first eight pages of [the paper](even-mansour-grover-optimal.pdf) for the idea, and keep going for the complete proofs. All its theorems are also proved in [Lean](lean), with nothing assumed.
