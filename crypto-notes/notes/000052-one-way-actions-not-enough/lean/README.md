# Formal proofs

This project proves the main theorems of the paper in Lean 4.34.1 with Mathlib, with nothing assumed. The oracle answers strings with bits. Honest algorithms and the eavesdropper are polynomial-time Turing machines, and the attackers who fail are Boolean circuits; all may query the oracle.

| Paper | Statement | Theorem |
|:-|:-|:-|
| **Theorem 1.1**, with one oracle for all its parts | `Main` | `main` |
| No relativizing proof gives key agreement or encryption | `NoRelativizingProof` | `no_relativizing_proof` |
| Neither has a fully black-box construction | `NoBlackBoxConstruction` | `no_black_box_construction` |
| Theorems 5.1 and 6.1(a), and Remark 5.6 | `SymmetricGroups` | `symmetric_groups` |
| Theorem 6.1(b) | `LinearGroups` | `linear_groups` |
| Theorem 6.1(c) | `ManySamples` | `many_samples` |

## What to read

To trust the results, read `OneWayActions/Statements.lean` and the folder `Definitions`, under 600 lines together. Theorem 1.1 does not need `BlackBox` or `LinearGroups`. The groups, among them `GL` and `SL`, and the linear algebra are Mathlib's. Machines, circuits, finite probability and interactive proofs come from the shared library. `Sanity.lean` tests the definitions: our circuits can do what machines and the paper's randomized circuits can, an action that a machine inverts is not one-way, small actions and subgroups meet or fail each notion as they should, some oracle does have key agreement, and the definition of a black-box construction can be met. For an oracle that is itself easy, membership in our NP and SZK implies membership in the usual classes, and ordinary key agreement and encryption imply the forms that are ruled out.

To see the argument, start from `Main.lean`. The oracle is defined in `Votes/Oracle`.

| Paper | Lean | File |
|:-|:-|:-|
| The sample predicts the vote (a variant of Lemmas 5.2, 6.4) | `Towers.predictable` | `Towers/AllParameters` |
| The oracle looks like its quotient (Lemma 5.3) | `Hashing.close_to_quotient` | `Votes/QuotientLemma` |
| In the quotient, every protocol is broken (Lemma 5.4) | `exists_attack` | `Attack/HeavyQueries` |
| Eve runs that attack inside her votes (Lemma 5.5) | `Hashing.Plan.Before.ex_failure_le`, `Hashing.exists_eavesdropper` | `Eve/OneTrial`, `Eve/Main` |
| Every tower gives an oracle (a variant of Definition 6.2, Theorem 6.3) | `Tower`, `Blueprints.separation`, `Towers.Resists.eventually_hard` | `Towers/Basic`, `Actions/Separation`, `OneOracle/Games` |
| Linear hashes form a tower (variants of Lemmas 7.1 to 7.3) | `linearTower`, from `isFair_combineRows`, `hasShortLists_linearHash`, `RandomHash.NoFalseWinner.tuples` | `Towers/Linear` |
| Definition 6.2 and Lemmas 7.1 to 7.3 as printed | `Printed.IsTower`, `Printed.correlation_matrices`, `Printed.correlation_flags`, `Printed.Piece.exists_list`, `Printed.tuples` | `Towers/Printed` |
| The towers of Sections 7.2 and 8.1 as printed | `Printed.isTower_translation`, `Printed.isTower_rightMultiplication`, `Printed.isTower_twoSided` | `Towers/Printed` |
| A printed tower gives an oracle (Theorem 6.3, with hardness Σ<sup>1/7</sup>) | `Printed.exists_oracle` | `Towers/Printed/Link` |
| The homomorphic function (Corollary 7.4) | `Vectors.eventually_hasHomomorphicOneWayFunction` | `Vectors/Homomorphic` |
| Zero knowledge (Corollary 7.5) | `Oracle.HasHardAction.hasHardLanguage` | `ZeroKnowledge/Orbits` |
| Hashing a matrix and its inverse (a variant of Section 8.1) | `LinearGroups.twoSidedTower` | `LinearGroups/TwoSidedTower` |
| One linear hash fails (Section 8) | `LinearGroups.exists_mem_lastColumn` | `LinearGroups/Misses` |
| The three kinds of subgroup are thin (Lemma 8.2) | `LinearGroups.Copy.isThin_of_isEasy_of_le` | `LinearGroups/Misses`, `LinearGroups/EasySubgroups` |
| Every pattern of products occurs (Lemma 8.3) | `LinearGroups.exists_pattern` | `LinearGroups/GramPatterns` |
| Seven elements of a coset give a frame, `HasElementary` (the last step of Lemma 8.4) | `LinearGroups.hasElementary_of_pattern` | `LinearGroups/Elementary` |
| The random subgroup misses the cosets of a thin subgroup (Lemma 8.4, and the form that the tower uses) | `LinearGroups.IsThin.pr_subspaces_meet_le`, `LinearGroups.IsThin.pr_meets_le` | `LinearGroups/Misses`, `LinearGroups/Thin` |
| Fully black-box constructions relativize (cited in the paper) | `GivesPublicKeys.relativizes` | `BlackBox/Relativizes` |

## Where Lean and the paper differ

**In the statements.**
- They are a little stronger. Eve breaks every protocol, not only large ones; an oracle gate counts as one gate; the actions are one-way at every point that can be drawn; zero knowledge holds against cheating verifiers; and the hardness 2<sup>n/300</sup> holds for all large n.
- Groups act on the left, so an attacker on one-wayness writes the inverse of the paper's element; inverting costs polynomially many gates. It may also succeed with probability exactly 1/Σ. The constant in the exponent absorbs both.
- Groups act on all strings of a given length, so there is no test of membership. Freeness applies to the points that can be drawn. Samplers work to any precision that is asked for.
- A protocol's size is the length of its description. The circuit of Theorem 5.1(b) is `Oracle.BreaksEveryProtocol.exists_circuit`.
- The functions fixed in advance in Theorem 6.1 are given as one function from strings to bits.
- Corollaries 7.4 and 7.5 are stated as parts of Theorem 1.1. Their form for the oracle of Theorem 6.1(a) is `corollaries`, whose statement is in `Main.lean`. The zero-knowledge prover is unbounded, as in the definition of SZK.
- The paper does not spell out what a black-box construction is given. Here it gets the algorithms and promises of Theorem 1.1 and no others, such as a test of valid encodings or an efficient prover; for (c) the simulator is the honest verifier's. (`GivesPublicKeys.relativizes` covers any boxes that the oracle computes.)

**In the proofs.** The lemmas are proved in the forms that the theorems need, mostly with other constants.
- Only the oracle of Section 6 is built, for all lengths. Theorem 5.1 follows from it.
- **Theorem 6.3 is proved in a weaker form than printed, which suffices for Theorem 6.1, and the error terms of Lemma 6.4 are not checked.** The proofs run on `Tower`, which has a level for every number of bits up to 101 log Σ. Every tower of Definition 6.2 gives one, and the hardness is then Σ<sup>1/7</sup>, not Σ (`Printed.exists_oracle`). Moreover, Σ is superpolynomial (the paper allows any Σ ≥ n<sup>b+2</sup>), games have polynomial size, ψ is injective, and L° acts freely on the support of a given invariant distribution of positions. The condition (Conditional universality) is not needed.
- Addition, the action and the transporter algorithm are all done by votes. A query names an algorithm that encodes and votes at a cost no larger than the query's length. The oracle answers 0 if the algorithm would spend more (`cutOff`). This is its price, not a bound in place of termination: hardness holds for all queries, and a padded query never runs out (`Hashing.eventually_serves`). Eve's attack is one such algorithm, so her machine makes a single long query. The parties and the attackers may make such queries too.
- **Lemma 5.4 is weaker than printed, and its rule differs.** Eve still makes the heavy queries, but her test for one averages over her views and is not conditioned on Good, and she outputs Alice's key from a second execution with the same view. An exchange argument replaces the product form. She makes (500(q + 2))<sup>14</sup> queries for δ = 1/100; the printed quadratic bound is not checked, and any polynomial will do.
- The main theorems build their towers directly, not through `Towers/Printed`. Their tower for Section 8.1 is built as a product of two linear towers, restricted to the pairs of a matrix and its inverse, with uniform matrices in place of uniform subspaces. So they need Lemma 7.1 only for uniform matrices, and Lemma 7.3 only for pieces that share one hash function. For the easy subgroups they need (Universality) only with error 1/4, because the transporter algorithm is a vote.

**Not formalized** are the illustrations that the paper cites or sketches (Anokhin's protocol and the attack on it, Simon's algorithm, and the test on two samples), and the theorems of other papers that Section 3 quotes.

To check these proofs, run `python3 check.py one-way-actions-not-enough` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
