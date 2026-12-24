# Feistel networks resist quantum queries far beyond the birthday bound, in Lean

For 0 < ε < 1 and all large b, a Feistel network with 10⁶/ε rounds and random tables of B = 2ᵇ entries resists B^(1−ε) quantum queries, in both directions, with advantage at most 1/B. This and the paper's other main results are proved with no hypotheses, in Lean 4.34.1 with Mathlib.

## What to read

To trust the results, read [Definitions](FeistelBeyondBirthday/Definitions.lean) and [Statements](FeistelBeyondBirthday/Statements.lean), which are about a hundred lines each. Besides Mathlib, they use finite distributions from `Shared.Probability.Definitions`, quantum query algorithms from `Shared.Quantum.Definitions.Queries` (with the states and unitaries of `States` beside it), and the balanced round from `Shared.Cryptography.Definitions.Feistel`. [Main](FeistelBeyondBirthday/Main.lean) says where each statement is proved, and [Sanity](FeistelBeyondBirthday/Sanity.lean) tests the definitions: security covers classical attackers with adaptive queries in both directions, near independence implies security, and a single round has neither.

| Paper | Statement |
|-|-|
| Theorem 7.1(a), the main result | `BalancedSecurity` |
| Theorem 7.1(b) | `BalancedIndependence` |
| Section 4: exact independence takes Θ(1/ε) rounds | `RoundsForIndependence` |
| Proposition 11.5, the simpler proof | `SecurityByPeeling` |
| Lemma 11.4: almost every key is good | `MostKeysAreGood` |
| Section 1: rB queries break the network | `KeySearchSucceeds` |
| Theorem 7.2, all three parts | `ContractingSecurity` |
| Section 5 and Table 1 | `AlmostTheWholeCodebook`, `ThreeNetworks` |
| Proposition 7.3 | `LimitOnIndependence` |

Both the paper and the Lean files have two proofs for balanced networks, each built from four steps. Begin with [Overview](FeistelBeyondBirthday/Overview.lean), the argument of the paper's first pages. The proof with O(1/ε) rounds is in [Balanced](FeistelBeyondBirthday/Balanced.lean).

| Step of the paper | Lean | File |
|-|-|-|
| Section 1: the search for the key is classical, and breaks contracting networks too | `exists_key_test`, `contracting_key_search` | KeySearch |
| (2.1), Lemmas 8.2 and 8.6: the sum of the biases | `BiasSumAtMost.resists` | Degree |
| Lemma 8.3, the pointwise bound, from one bound on both sums of biases | `BiasSumAtMost.exists_wiseIndependent` | Degree |
| Section 3.2: rare keys make collisions in bulk | `VanishesOn.not_isGoodKey`, `grid_makes_sum_large` | Grid |
| Section 3.3: good keys do not | `pr_allCollide_le_pow` | Contracting/Coincidences |
| (2.2): good keys have small biases | `good_keys_have_small_biases` | Overview |
| Lemma 9.3: the forest bound | `Equations.forest_bound` | Contracting/Forest |
| Lemma 9.5: one subnetwork | `subnetwork_bias_simple`, `subnetwork_bias`, `subnetwork_bias_one` | Contracting/Subnetwork |
| Corollary 9.6, for the parameters of Theorem 7.2 and Proposition 11.5 | `Admissible.several_subnetworks`, `bias_sum_small` | Contracting/Explicit, Overview |
| Lemma 10.1: peeling | `pr_not_peels_le` | Contracting/Peeling |
| After Theorem 7.2: 74/ε³ rounds for small ε | `contractingRounds_le` | Contracting |
| Lemma 11.1: expansion, or list recovery | `most_keys_listRecoverable` | ListRecovery |
| Lemmas 11.2 and 11.3: multicollisions and decoupling | `pr_not_fewShareTwo_le`, `pr_not_decoupledEverywhere_le` | ListRecovery/Multicollision, ListRecovery/Decoupling |
| Proposition 12.1: the shifting part, and the whole subnetwork | `middle_part`, `subnetwork_hasSmallBiases` | Middle, Balanced |
| Lemma 12.2: the spreading part | `outer_part` | Outer |
| Lemma 12.3, as an exponential moment | `rarelyHits_walk` | Middle/Walks |

## Where Lean and paper differ

The Lean proves Theorem 7.1 and Proposition 11.5 by the paper's routes, with its numbers of rounds in the statements and in the lemmas of Sections 11 and 12. The errors O(1/B) are 1/B, and Theorem 7.1(a) allows B^(1−ε) queries. Some constants inside the proofs are looser. Theorem 7.1 uses 700 subnetworks, not 500, Lemmas 11.2 and 11.3 lose constant factors, and Lemmas 11.1 and 12.2 lose larger powers of b than the proofs in the paper do. Proposition 12.1 and Lemma 12.2 give a cipher within small statistical distance of the network, rather than the event (2.2) on the key. The paper's estimates of how large b must be are not formalized. The statements for balanced networks name no word length, and their Lean proofs need far longer words than those estimates.

Some steps have other proofs. The shifts come from the small-bias generator of Alon, Goldreich, Håstad and Peralta instead of a random set. Patterns with many collisions are bounded by an exponential moment instead of a union bound. Lemmas 11.4 and 12.2 share one count, which uses forests of stars and the two halves of the network instead of ranks and windows. Deletion is proved by induction, and the event of Theorem 7.1(b) discards the permutations that are too likely.

`AlmostTheWholeCodebook` has 1000/ε³ rounds, so that it holds for every ε. Lemma 8.6 is proved without representation theory. The attacks and security bounds that the paper quotes from others are neither formalized here nor used. The attackers in the statements gain from superposition: in [note 000110](../../000110-quantum-secure-luby-rackoff/lean/README.md), they break four rounds with O(b) queries.

To check these proofs, run `python3 check.py quantum-feistel-beyond-birthday` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
