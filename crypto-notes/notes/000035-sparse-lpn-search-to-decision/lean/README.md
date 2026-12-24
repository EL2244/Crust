# One-way means pseudorandom for sparse LPN and Goldreich's function, in Lean

The paper's three theorems and the abstract's bound on the advantage are proved end to end, with nothing assumed. So are the two reductions behind them, with their numbers of samples and their costs, the tightness of parts (a), and the equivalence of search and decision at all exponents, for noise rates bounded away from 1/2. The project uses Lean 4.34.1, Mathlib and the shared library.

## What to read

[Definitions](SparseSearchToDecision/Definitions.lean) and [Statements](SparseSearchToDecision/Statements.lean) have Section 3, in about 330 lines. [QuantitativeDefinitions](SparseSearchToDecision/QuantitativeDefinitions.lean) and [QuantitativeStatements](SparseSearchToDecision/QuantitativeStatements.lean) have the reductions and the further versions, in about 230. They use Mathlib's real powers, filters and asymptotic notation, and the shared library's finite distributions, local functions, Boolean circuits and Turing machines.

[Sanity](SparseSearchToDecision/Sanity.lean) tests the definitions. The predicate x₁ + x₂ + x₃ + x₄x₅ has t = 3, a girth above w makes the outputs w-wise independent, the bounds on the girth can be met, and guessing does not refute the hardness assumptions. Without noise, Gaussian elimination refutes both the assumptions and the conclusions, for circuits and for machines, and without the condition on the girth the advantage is not negligible.

[Main](SparseSearchToDecision/Main.lean) has a map of the proof. [Estimator](SparseSearchToDecision/Estimator.lean) holds the idea: short lists always suffice to measure some component of a predictor. The solver for sparse LPN is given in detail in [Lpn/Algorithm](SparseSearchToDecision/Lpn/Algorithm.lean).

## Paper and Lean

Names are in the namespace `SparseSearchToDecision`.

| Paper | Lean | Where |
|-|-|-|
| **The abstract's bound on the advantage**, which is trivial for σ ≥ t/2 | `only_repeats_help`, `only_overlaps_help` | `Main` |
| **The example with n^1.41 and n^1.4 samples** | `three_bit_example` | `Main` |
| **Theorem 3.2**, for circuits and for machines | `sparse_lpn_theorem`, `sparse_lpn_uniform` | `Main` |
| **Theorem 3.3** | `local_functions_theorem` | `Main` |
| **Theorem 3.4** | `sparse_lpn_subexponential`, `local_functions_subexponential` | `Main` |
| **The same threshold** | `…_same_threshold` | `Threshold` |
| **Search is not hard above 1 and t/2, Remark 9.6** | `…_easy_beyond` | `Threshold/Beyond` |
| **Tightness, Remark 9.5** | `…_tight`, `compare_twins_is_efficient`, `chance_of_repeat`, `chance_of_overlap` | `Tightness` |
| **Table 1, Corollary 9.2** | `solver_from_distinguisher`, `inverter_from_distinguisher` | `Parameters/FewSamples` |
| **Theorem 6.1** | `lpn_reduction` | `Lpn` |
| **Theorem 7.1** | `predicate_reduction` | `Predicates` |
| The girth is large; a constant girth (Section 3.2) | `girth_is_large`; `…_constant_girth` | `Main` |
| Remarks 9.3, 9.4 | `…_quasi_polynomial`, `…_with_repetitions` | `Parameters/`, `Main` |
| Lemmas 4.3, 4.4, 4.7 | `pr_closedOver_le`, `pr_hasCover_le`, `vote_follows_sign` | `Covers/`, `Vote` |
| Lemma 5.2, and the case that the reductions use | `Hybrid.exists_edge`, `exists_predictor` | `Estimator/` |
| Lemmas 5.4, 5.5, 5.6 | `meanSign_estimate`, `sum_variance_plugIn`, `covers_are_light` | `Estimator/` |
| Proposition 5.7 | `IsPredictor.components_measurable` | `Estimator` |
| Lemmas 6.2, 6.3 | `Lpn.exists_sensitive_test`, `Lpn.pr_score_le` | `Lpn/` |
| Proposition 7.2 | `exists_statistic` | `Statistic` |
| Lemma 7.3 | `CorrelationImmune.ex_prod_eq_zero`, `.ex_mul_prod_eq_zero` | `Statistic/Immunity` |
| Lemmas 7.4, 7.5, 7.6 | `Statistic.exists_clean`, `.sq_cross_term_le`, `.IsClean.sum_blindPart_sq_le` | `Statistic/` |
| Proposition 8.2, Lemmas 8.3, 8.4 | `Recovery.hasSensitiveTest_of_statistic`, `.le_pr_selection_good`, `.HasSensitiveTest.listsOutside` | `Recovery/` |
| Lemma 9.1 | `advantage_le_of_weak`, `advantage_given_girth_le_of_weak`, `subexponential_advantage_le_of_weak`; the range (5.1) in `SmallExponent.affordable_power` | `Parameters/` |

Here `…` stands for both `sparse_lpn` and `local_functions`.

## Where they differ

In the statements:
- Exponents are real numbers, except that σ is rational in the versions for machines. Machines toss fair coins, while in the paper a machine may draw from any finite range.
- The reduction of Theorem 6.1 asks all its questions at once. Its time is polynomial in m′ and n^L, and the paper's bound is m′ · n^O(L). The two bounds agree when m′ ≤ n^O(L), which is the case in every application.
- Corollary 9.2 is stated as in Table 1, for m ≥ n, γ ≤ 1, advantage C m²/n^k and m n^γ samples. The algorithm is told b and L.
- The bound in the abstract, the same threshold, the constant girth and Remarks 9.3 and 9.6 are stated for circuits, and Remark 9.3 is stated with keys of 6n bits for Goldreich's function. Remark 9.5 and the chances of a repeat or an overlap are stated for m = n^σ with 1 ≤ σ < t/2. The advantage in Remark 9.5 is stated as a lower bound, as tightness requires.

In the proofs, where each file's opening comment has the details:
- The predictor makes its null samples by relabelling listed ones, and for sparse LPN the length of each list is a power of two. This is why fair coins suffice.
- Lemma 5.5 is checked for one input and then multiplied over the inputs. Lemma 7.4 subtracts bounded functions of a partial assignment in place of indicators. Section 8 works with finitely many samples throughout, and Section 9 argues in the contrapositive.
- Some constants in the lemmas differ, among them those in q, ζ and the gaps of the two sensitive tests.

## Not formalized

The comparison with earlier reductions is left alone, and so are the sampling of hypergraphs with a constant girth and the remarks that rest on other papers: low noise, subexponential algorithms, advice about the hypergraph, and the assumption of Ragavan, Vafa and Vaikuntanathan.

To check these proofs, run `python3 check.py sparse-lpn-search-to-decision` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
