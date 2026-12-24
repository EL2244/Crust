# Finding hash collisions is not NP-hard unless the polynomial hierarchy collapses, in Lean

The paper's theorem and all its corollaries are proved, from Turing machines up. **Nothing is assumed.** The two earlier results that the paper relies on are proved here too: the protocol of Goldwasser and Sipser, and the theorem of Boppana, Håstad and Zachos that NP ⊆ coAM collapses the hierarchy to its second level. The Cook–Levin theorem is proved in the shared library.

The project uses Lean 4.34.1, Mathlib and our shared library.

## What to read

[Definitions.lean](CollisionNP/Definitions.lean) defines Sam, randomized adaptive reductions, the attackers, hash families and PWPP. [Statements.lean](CollisionNP/Statements.lean) states the eleven theorems. They depend on Mathlib and on the shared library's definitions of polynomial time, oracle algorithms, circuits, SAT, NP, AM and PH (`Shared.Complexity.Definitions.*`, and `Shared.ProofSystems.CNF` for formulas) and of finite probability (`Shared.Probability.Definitions`).

| Paper | Theorem |
|-|-|
| Title | `collisions_not_NP_hard` |
| Abstract: one hash family based on SAT collapses the hierarchy | `hashing_from_SAT_collapses`, `hash_family_barrier` |
| Theorem 1.2 | `main_theorem` |
| Corollary 1.3 | `collision_finder_barrier` |
| Corollary 11.2 | `multicollision_finder_barrier`, `collision_sampler_barrier` |
| Section 11, on the two weaker kinds of family | `multicollision_family_barrier`, `distributional_family_barrier`, and `fresh_collisions_barrier` for an attacker with hidden coins |
| Section 11, on PWPP | `pwpp_barrier`, with `Barrier.collapse` |

A barrier is worthless if its model of reductions is too weak, so three files test the model.

- [Sanity/Basic.lean](CollisionNP/Sanity/Basic.lean): the model contains BPP and all Turing reductions, and it decides some problems with Sam, a collision finder or a collision sampler that seem to need them. This file also computes the law of Sam and shows that the attackers exist. Broken versions fail: a sampler of trivial collisions is no attacker, the deciders of a language outside AM form no barrier, and an oracle that samples from the fiber of a fixed point decides satisfiability.
- [Sanity/Machines.lean](CollisionNP/Sanity/Machines.lean): the model contains every randomized polynomial-time oracle machine with a finite control and stacks, whose queries and answers are plain strings. The title, the collapse from one hash family and Theorem 1.2 follow for these machines. A `Reduction` has to ask about a well-formed key whatever the answers are, while a machine may send any string, so this also covers families whose keys are hard to recognize.
- [Sanity/Lossy.lean](CollisionNP/Sanity/Lossy.lean): the model contains the textbook proof that lossy functions give collision resistance, which uses both coins and the attacker.

## The proof

| Paper | File | What happens |
|-|-|-|
| Definition 7.1 | Proofs | What Merlin can prove is an NP predicate |
| Section 7 | ArthurMerlin | After one random string, Arthur-Merlin proofs become ordinary proofs: `AMProvable.setup` |
| Lemma 7.2 | Counting, Bounds | `goldwasser_sipser` (as a promise problem in AM: `Sanity.manyAccepted_inAM`), `AMProvable.sum`, and rules for provable bounds on real numbers |
| Definition 8.1 | Samplers | `Sampler` |
| Construction 8.2, Lemma 8.3 | Tickets, Branching, **Lottery**, Protocol | `Wins`, `Certifies.pr_wins_le`, `Certifies.le_pr_wins` |
| Lemma 9.2 | **Lists** | Ninety-nine heads are evidence of a tail: `listSampler`, `hasSampler_level` |
| Lemma 10.1 | **Entropy**, Draws | `provableAbove_meanLogFiber`, `drawable_sam` |
| Lemmas 9.1 and 10.2 | Levels | `provableAbove_shareBound`, `mean_level`, `level_near` |
| Proposition 10.3 | OneQuery | `Drawable.exists_twoSamplers` |
| Section 10.4 | Runs, Main | `amProvable_chain`, `provableBelow_process` |
| Section 11 | Attackers/, Corollaries | Sam imitates a random attacker: `Imitable.barrier` |
| Cited | Collapse | `collapse_of_refutable`, `boppana_hastad_zachos` |

The three files in bold hold the paper's three ideas.

## Where Lean and the paper differ

The statements are the paper's, except that a query may have n = 0 or w = 0, and that any NP-hard promise problem may stand for the NP-complete language. Rather than padding, the samplers for a family have any accuracy 2^-t and any number of random bits that is at least 8(s + 2n + t) + 8, where s is the length of the key. The survey of earlier work and of limits in Section 6 is not formalized. The proof differs in these ways.

- The paper's certificate circuits become NP predicates, and explicit precisions such as 9wn/J become "any inverse polynomial". The parameters (10.5) have other constants.
- A batch of independent queries to Sam counts as one draw. So the algorithm is repeated side by side, and the trials of Section 11 are made all at once. What comes out is a little stronger than Theorem 1.2: Merlin can prove the probability of each verdict to within any inverse polynomial (`Reduction.provableBelow_verdictFresh`).
- The samplers do not round weights. The lottery rounds them, once, losing up to δ on each token. So the lower bound of Lemma 8.3 reads (α − d(ε + |T|δ))/(d + 1), where T is the finite set of tokens. With tokens of ℓ bits and tickets of β bits, |T|δ = 2^(ℓ−β).
- An imitated collision finder may be wrong with exponentially small probability, where the paper conditions it on being right.

To check these proofs, run `python3 check.py collisions-unlikely-np-hard` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
