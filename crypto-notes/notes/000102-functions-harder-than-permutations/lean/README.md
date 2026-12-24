# Function inversion in Lean

This project proves the results of *With Advice, Random Functions Are Harder to Invert Than Permutations*, by the printed proof and with the printed parameters. It uses Lean 4.34.1 and Mathlib. Nothing is assumed, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

| In the paper | Theorem |
|-|-|
| Theorem 1.2: *ST* ≥ *cM* log² min(*T*, *M*/*T*) | `function_lower_bound` |
| One can take *c* = 10⁻¹¹ε³ and *C* = 2^(10⁶ε^(−3/2)) | `explicit_constants` |
| A random function requires *ST* = Ω(*N* log² *N*) | `random_functions_need_log_squared` |
| *O*((*N*/*T*) log *N*) bits do not suffice once log min(*T*, *N*/*T*) grows faster than √(log *N*) (Section 3) | `beyond_one_logarithm` |
| Every permutation can be inverted with *ST* ≤ 4*N*⌈log *N*⌉ | `permutation_upper_bound` |
| For *T* ≤ *N*^(1−δ), a random permutation requires *ST* = Ω(*N* log *N*) | `permutation_lower_bound` |
| A random function needs Ω(log *N*) times as much advice as any permutation | `separation` |
| At *T* = √*N* and ε = 1, a random function needs more advice than any permutation once log *N* ≥ 2·10¹² | `separation_at_square_root` |

Where the paper fixes *T* = *N*^α, the statements allow every *T* between *N*^δ and *N*^(1−δ).

Not formalized are the other results that the paper cites (Hellman's trade-off, the circuit barrier and the rest of Section 3).

## What one must read

[Definitions.lean](FunctionInversion/Definitions.lean) defines an inverter and its success probability, and [Statements.lean](FunctionInversion/Statements.lean) states the eight results. Both files are a page long. The shared library supplies their finite probability distributions (`Law` and `unif`, in `Shared.Probability.Definitions`) and their decision trees (`QueryAlg`, in `Shared.Cryptography.Definitions.Queries`). For everything else they use Mathlib.

[Sanity.lean](FunctionInversion/Sanity.lean) tests the model. A deterministic inverter is the same thing as a rule that chooses each of *T* queries, and then the output, from the advice, the challenge and the answers so far. Every `PMF` on the deterministic inverters is a randomized inverter, and its success probability on a random function is the expected fraction of the pairs (*f*, *x*) that it inverts. So Theorem 1.2 can be read as a count, with no decision trees or distributions (`lower_bound_by_counting`). A table of preimages and exhaustive search both succeed with probability 1, so the lower bounds are not vacuous. With no advice and no queries, the probability is at most 1/*M* + 1/*N*. Some trees and functions meet Definition 5.1, and trees that query nothing do not.

## The proof

[LowerBound.lean](FunctionInversion/LowerBound.lean) derives Theorem 1.2 from two halves. An inverter with little advice makes many functions admissible ([Reduction.lean](FunctionInversion/Reduction.lean)), and few functions are admissible ([FewAdmissible.lean](FunctionInversion/FewAdmissible.lean)). The two logarithms in the second half are `many_selected` and `each_point_counts`. The step that fails for permutations is `plant_eq_collide`.

| Section | Modules | Numbered statements |
|-|-|-|
| 4 | `Parameters`, `Trees` | 4.1 `Tree.same_queries` and `Adaptive.meets_iff`; 4.2 `chain_rule` and `forget_klAtMost` |
| 5 | `Admissible`, `Reduction` | 5.1 `Admissible`; 5.3 `many_admissible` |
| 6 | `Locations`, `Selection` | 6.1 `Location`; 6.2 `few_triangles`; 6.3 `pr_candidate`, `selected_not_covered` and `selection_rate` |
| 7 | `Intersections` | 7.1 `FixesHistory`, `heavy` and `lightTree`; 7.2 `overlap`, `offshoot` and `γ`; 7.3 `few_followingPairs`; 7.4 `small_overlap_small_γ` |
| 8 | `Verifier/`, `FewAdmissible` | 8.1 `segment_looks_uniform`; 8.2 `overlap_small`; 8.3 `most_rounds_good`; 8.4 `soundness`; 8.5 `completeness`; Proposition 5.2 `few_admissible` |
| 1, 2.1 | `Permutations/`, `Main` | the two bounds for permutations, and the separation |

The formal lemmas differ from the printed ones in a few ways. The opening comments of the files note smaller changes of route.

- "*P* is sufficiently large" means η²*P* ≥ 10⁶, and *P* need not be a power of two.
- Proposition 5.2 is proved without |*U*| ≤ 2*n*, because a second moment replaces the Chernoff bound in Case 3 of Lemma 8.5.
- Fact 4.2 is stated for one step, together with Pinsker's inequality.
- Lemmas 8.1 and 8.3 are stated for any joint law of the function and the earlier rounds whose divergence from a uniform, independent function is at most *P*⁸*m*₀ nats. The real experiment stays within this bound under (8.1), as `little_is_known` shows, and Lemma 8.5 takes (8.1), with *D* in nats, as its hypothesis `NotTooRare`.
- The final count uses Lemma 8.4 for a witness that is guessed entry by entry (`blind_soundness`). One bound on the divergence between the real experiment and this ideal one serves both in Lemma 8.1 and in the final count.

## Checking it

To check these proofs, run `python3 check.py functions-harder-than-permutations` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
