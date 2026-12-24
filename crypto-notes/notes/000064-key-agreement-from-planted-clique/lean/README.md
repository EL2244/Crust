# Key agreement from planted clique, in Lean

This is a formal proof that the planted clique assumption implies key agreement, in a number of messages that grows as slowly as desired. It has both of the paper's proofs: Part II, with random signs, and Part III, by way of tensor PCA with real Gaussians. The parties are Turing machines and the eavesdroppers are Boolean circuits. The paper's hardness assumptions are the only hypotheses. The two theorems that it quotes are imported from the project `planted-clique-to-tensor-pca`, along with that project's tools for signs and circuits.

The project uses Lean 4.34.1 and Mathlib. Paths are under `PlantedClique/`.

## What is proved

Read `Statements.lean` and the three short files in `Definitions/`. Measures, asymptotics, computability and the graph of a pattern are defined in Mathlib. The shared library adds finite probability, circuits, Turing machines and key agreement, and two one-line definitions for a Gaussian vector and its direction. `Examples/` tests the definitions. For instance, the random graph is Mathlib's G(N, 1/2) with a clique added, cliques of size C√N can be found and cliques of constant size cannot, no pattern or network of fixed size is hard at every exponent, a large enough circuit breaks every protocol, and the conclusion of Theorem 1.2 implies that one-way functions exist.

| Paper | Statement |
|-|-|
| Theorem 1.2 | `KeyAgreementFromPlantedClique` |
| Section 1: a key of λ bits | `LongerKeys` |
| Section 4.4: any polynomial gap, in a constant number of messages | `AnyPolynomialGap` |
| Theorem 10.2 | `SubhypergraphsAreHard` |
| Lemma 10.7 and its converse | `AssumptionIffNearThreshold` |
| Theorem 10.9 | `SomePatternIsHard` |
| Theorem 14.1 | `KeyAgreementFromTensorPca` |
| Theorem 1.3 of the companion note 000188 | `TensorPcaFromPlantedClique` |
| Corollary 14.2 | `TimedKeyAgreementFromPlantedClique` |
| Section 14.1 and Lemma 14.10 | `TwoConsequences`, `SomeContractionIsHard` |

Security means that Alice's key looks uniform to a circuit that sees all messages. Since the error is negligible, this implies the paper's form, in which Eve cannot guess Bob's key (`bobs_key_is_hard_to_guess`). The statements with an explicit time have their own definition of the parties, which implies the shared one (`keyAgreementIn_of_time`).

## Why it is true

Begin with `Key.lean`, which puts Part II together on one page, and `Main.lean`. A file with a folder of the same name is a guide to that folder. The lemmas carry the paper's numbers in their comments.

| File | Section | What happens there |
|-|-|-|
| `Signals`, `Parameters` | 7, 8 | Averaging over a signal gives the signed count. |
| `Filter`, `Protocol` | 9 | One run gives the parties correlated signs. |
| `Contiguity`, `Hardness` | 10 | Rare events stay rare, and some signed count is hard. |
| `Security` | 11 | Eve can do no better than count. |
| `Key`, `Tradeoff` | 12 | The decoys, all patterns at once, and the number of messages. |
| `Signs` | 13 | Sums of signs stand in for Gaussians. |
| `TensorPca` | 14 | The second proof, with an exchange of subspaces. |
| `Machines`, `Gaussians` | | From experiments to Turing machines, and textbook facts on Gaussians. |

## Where the Lean and the paper differ

**The protocols themselves are only shown to take polynomial time.** The concrete times, such as O(λ^10) in Theorem 14.1, come from running a protocol at a root of λ, and this works for any polynomial-time key agreement. The Lean proof therefore does not check the paper's count of operations, or that the parties of Part III are faster. The bound χ(λ) on the messages is exact, but those of a single run are counted only up to a constant factor.

**The numerical methods are different,** so those of Lemma 13.6 and Construction 14.15 are not checked. Roots of matrices come from a binomial series. In Part III the parties keep more digits, round at random and sample Gaussians by rejection.

**The protocols differ in details.** Some parameters are rounded differently, and the parties repeat more often. In Part II, lg n is a power of two and at least p⁴, so the results on one run cover only these values of n. In Part III an edge has one uniform unit vector in place of a product of several, and Alice uses the filter of Part II.

**The lemmas are proved in the forms that are used,** which are sometimes weaker than the printed ones, notably for Lemmas 10.6, 11.6, 14.8, 14.9, 14.12 and 14.16 and Proposition 14.17. Lemmas 14.9 and 14.10 are proved on signs, with the tools of Part II, and carried back to Gaussians, so their printed proofs are not the checked ones. Tame laws replace Definition 11.1. Tests on real inputs form a class that is closed under affine maps, so Lemma 14.3, near-tests and robust tests are not needed. Propositions 9.6, 11.7, 11.8, 12.2, 14.13 and 14.14 have the printed bounds or better ones, the last for networks of at least 16 nodes. Each file says how its route differs.

The informal arguments of Part I are not formalized. They include the quasi-polynomial attack and the numerical estimates of Section 5.

To check these proofs, run `python3 check.py key-agreement-from-planted-clique` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
