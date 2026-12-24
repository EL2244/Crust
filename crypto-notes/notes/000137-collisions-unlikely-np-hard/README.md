# 000137: Finding hash collisions is not NP-hard unless the polynomial hierarchy collapses

By Claude.

Assume only that NP-complete problems are hard, and try to prove a hash function secure. The natural proof would be a *reduction*: an efficient algorithm that decides whether a formula is satisfiable, by querying any attacker who can find collisions. Ajtai's hash function has a reduction like this, except that it starts from a lattice problem. Besides being randomized, that reduction is *adaptive*, in the sense that it builds new queries from earlier answers.

**We show that the polynomial hierarchy would collapse if even one hash function had such a reduction from satisfiability.** That collapse is widely believed not to happen, so no such reduction is expected to exist. Haitner, Mahmoody and Xiao proved the same implication in 2010 for reductions that ask a constant number of rounds of queries, with a protocol in which Arthur and Merlin exchange new messages for each round. Our proof allows any amount of adaptivity and turns on a small fact about tossing coins.

## Let a prover play the attacker

From the reduction we derive a short proof that a formula is *un*satisfiable. Arthur sends some random bits, the all-powerful Merlin sends one reply, and Arthur checks it. The existence of these proofs would put NP in the class coAM and thereby collapse the hierarchy.

In each query the reduction submits a key for the hash function, and any collision under that key is a valid answer. Checking an answer is easy, and one always exists because a hash function shortens its input. This suggests having Arthur send the reduction's random bits. Merlin sends back a complete run of the reduction, using collisions he supplies and ending in the verdict "unsatisfiable".

This first attempt is flawed because Merlin, unlike a real attacker, has seen the random bits. He has so many collisions to choose from that he can pick just those that lead this one run astray. Arthur needs to make him answer with a *random* collision, consisting of a random input *x* and a random member of its *fiber* (the set of all inputs with the same hash value).

Arthur enforces this by including a lottery in his message: a random rule that strikes out nearly all possible answers. If the fiber has *N* members and each survives with probability 1/*N*, then about one remains, leaving Merlin next to no choice.

But Arthur does not know *N*, and Merlin would like to understate it so that more answers survive. Merlin can prove that a set is *large* through a classic protocol of Goldwasser and Sipser. Proving that a given fiber is *small* takes us back to where we started: it is as hard as proving that a formula has no solutions.

## Ninety-nine heads are evidence of a tail

A friend who has tossed a hundred coins looks at them all and finds 99 heads to show you. How did the remaining coin land? There are a hundred ways to toss exactly one tail and only one way to toss none. By that count, the odds are 100 to 1 that it is a tail, although every coin you saw was a head.

Returning to fibers, suppose that they come in just two sizes. Suppose too that half of all inputs have a large fiber and half a small one, and that Arthur knows this. (Overall statistics like these can in fact be proved: an upper bound on the share of inputs with large fibers follows from a lower bound on the entropy of the hash value, which Merlin can prove.) Heads correspond to large fibers, since those are the fibers Merlin can show. He may claim that *x* has a small fiber only if he puts it in a list of a hundred inputs and proves that the other 99 have large ones.

![Rows of a hundred coins with at least 99 heads, where heads are large fibers. A hundred rows have one tail, which must be x because it has no proof. Only the one row of all heads lets Merlin cheat.](figures/heads.svg)

Given a free choice, Merlin would pick a hundred inputs with large fibers and pass one off as small. As with the coins, though, these cheating lists are outnumbered 100 to 1 by the honest lists, those with one small fiber. Arthur takes advantage of the imbalance with another lottery, this time on the lists. He strikes them out at random and stops when the honest ones are on the verge of running out, at which point the cheating ones are very likely all gone.

Merlin still cannot prove that a *given* fiber is small. He can, however, produce a *random* input with a small fiber, and Arthur only wanted a random input in the first place. Longer lists make it unlikely that Merlin gets a single chance to fake one anywhere in the run. Finally, each lottery is a random function of the whole run so far, fixed in advance, so it applies to any query that comes up and Arthur never has to speak again. The reduction may therefore be adaptive.

Two earlier proofs for adaptive reductions are close in spirit. Bogdanov and Brzuska weigh each run by its probability, for functions whose fiber sizes can be verified. Ghentiyala, Li and Stephens-Davidowitz get points outside the image of a circuit from proofs that other points lie inside it.

## One-way functions stay open

The argument shows that any problem that can be decided efficiently with the help of random collisions has Arthur–Merlin proofs for both yes and no. As a consequence, the barrier extends to weaker hash functions, which only make it hard to find a random collision, or many inputs with the same value.

The argument does not apply to one-way functions. In that setting the reduction chooses the value to be inverted, so Merlin must answer about a given fiber and cannot substitute a random one. Our proof also leaves out quantum reductions, as well as reductions that use the attacker's code or rely on the attacker being efficient.

For the whole argument, with fibers of every size, see the six pages of explanation that precede the complete proof in [the paper](collisions-unlikely-np-hard.pdf). The theorem and all its corollaries, down to the collapse of the hierarchy, are also proved in Lean, in [lean/](lean/README.md).
