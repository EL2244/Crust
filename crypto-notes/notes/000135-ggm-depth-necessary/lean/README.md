# The depth of GGM, in Lean

A length-doubling generator gives a fully black-box pseudorandom function in *r* rounds **if and only if** *r* = ω(log *n*). This project proves that equivalence twice, once in the paper's model, which counts only calls, and once for Turing machines that run in polynomial time, with keys, inputs and values of *n* bits and a depth *r* that can be computed in polynomial time. It proves both theorems of the paper, the proposition and the three lemmas, as well as the classical constructions that the paper compares them with. Nothing is assumed. It uses Lean 4.34.1 and Mathlib.

To see what is claimed, read [Definitions.lean](PRFDepth/Definitions.lean), [Machines.lean](PRFDepth/Machines.lean) and [Statements.lean](PRFDepth/Statements.lean), about 500 lines with their comments. Beyond Mathlib, they take finite probability, bit strings, rates of growth and polynomial time from the shared library. To see why it is true, start with the score in [Score/Definition.lean](PRFDepth/Score/Definition.lean) and with [Main.lean](PRFDepth/Main.lean).

| In the paper | In Lean, counting calls | For machines |
|-|-|-|
| The depth ω(log *n*) is necessary and sufficient | `depth_of_ggm` | `depth_of_ggm_in_poly_time` |
| So is ω(1), from *n* bits to *n*², on the same terms | `depth_of_wide_ggm` | `depth_of_wide_ggm_in_poly_time` |
| Theorem 4.1 with Remark 6.2, for weak and ordinary functions | `no_prf_with_few_rounds` | |
| Theorem 4.1(a) | `rounds_from_linear_stretch`, `rounds_from_one_way_functions` | |
| Theorem 4.1(b) | `rounds_from_polynomial_stretch` | |
| Theorem 4.2 | `rounds_bound_stretch`, `no_stretch_from_one_way_functions` | |
| The leaves of the tree meet it | `tree_attains_stretch` | `stretch_of_ggm_in_poly_time` |
| Its base is exact for every real σ | `base_is_exact` | |
| So is its limit *n*<sup>o(1)</sup> on the rounds (Section 3) | | `round_limit_is_exact` |
| The introduction's bound 2<sup>*r*</sup>*n*, for any *r* | `each_round_at_most_doubles` | |
| Lemmas 5.1 to 5.3 (stated beside their proofs) | `weight_stable` and `stability`; `ex_weight_le` and `soundness`; `coupling` | |
| Proposition 6.1, with its constants | `useless_distinguisher` | |
| Remark 6.3 | `distinguisher_defeats_lists`, `no_reduction_chosen_afterwards` | `no_machine_chosen_afterwards` |
| GGM with *n* calls (stated beside its proof) | `ggm_isPRF` | `ggm_isPRF` |
| GGM with Levin's hashing, for keys of *n* bits | `tree_attains_depth` | `tree_in_poly_time` |
| A generator fed its own output | `iteration_attains_stretch` | `iteration_in_poly_time` |

## The two models

As in Section 4, constructions and reductions are decision trees: their calls are counted, and their running time is not. So the lower bounds cover all polynomial-time constructions and reductions, and more. That is proved for constructions, and for reductions to a generator of polynomial stretch or to a one-way function (`constructions_are_covered`, `reductions_are_covered`, `inverters_are_covered`).

The classical constructions match the bounds on the depth for generators from *k* bits to 2*k* or *k*², and the bound on the stretch as long as it is polynomial. When the depth and the generator's output length can be computed in polynomial time, each construction and each reduction is a polynomial-time Turing machine with an oracle and no advice. The games are the same as in the first model, so a reduction may depend on the adversary's polynomial, and an adversary against a generator has no coins. Both models use the same construction and the same security proof. No construction from a one-way function is formalized.

[Sanity.lean](PRFDepth/Sanity.lean) tests the model. Our definition of a fully black-box weak pseudorandom function is equivalent to the paper's wording, and every adaptive query algorithm is an adversary against an ordinary one. Relative to any oracle, some slow adversary breaks a function, or a generator that stretches its seed; a reduction therefore has to win against every oracle. The lower bounds are applied to three constructions, including a single call at a point that depends on the key and the input. Machines ask well-formed questions, and Remark 6.3 also holds for machines that put any other questions to the adversary.

## Differences from the paper

- Remark 6.3 is proved for every countable list of polynomial reductions, and so for all machines if the generator's stretch is polynomial, with "all large *n*" in place of *n* ≥ 384. The reductions share the allowed error, where the paper merges them into one.
- The paper passes from weak to ordinary functions in one sentence. Ordinary functions are defined separately here: the adversary is adaptive and randomized, and the reduction may rewind it. The lower bound uses an adversary that asks fixed points.
- Costs are real numbers, so Lemma 5.2 needs only ρ<sup>*r*</sup>(*n* + *t*) bits of output.
- Both theorems come from one asymptotic form of Proposition 6.1, with *a*(*k*) = 4√*k*, which treats a list of reductions and keys of any length at once.
- The paper's product measure is not needed. The oracle and the thresholds are drawn up to a finite length, and compactness gives one pair for all lengths.
- The paper only cites Levin's hashing. Here the first of the *r* calls expands the key into a Toeplitz hash function and the root of the tree.

To check these proofs, run `python3 check.py ggm-depth-necessary` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
