# The symmetric group has diameter exp(O(log³ n / log log n)), in Lean

Every result of the paper's front page and introduction is proved here, with the printed constants and **with nothing
assumed**. In particular the classification of finite simple groups is not used. The project uses Lean 4.34.1 and
Mathlib. The representation theory of the symmetric group (Specht modules, Young's rule) and Hölder's inequality for
Schatten norms come from the shared library, where they are proved.

## What to read

To trust the result, read [Definitions](GroupDiameter/Definitions.lean) and [Statements](GroupDiameter/Statements.lean).
The title is stated in Mathlib's terms alone, as a bound on `(SimpleGraph.mulCayley S).ediam`. Theorem 1.1 needs one
line of ours, `IsProductOfAtMost`, which says that an element lies in a product set `S ^ k` with `k ≤ d`. The statements
about random walks take two notions from the shared library: finite probability distributions (`Law`, in
`Shared.Probability.Definitions`) and the χ²-divergence (`chiSq`, in `Shared.Probability.Entropy.Definitions`).
Convolution is written as multiplication. [Sanity](GroupDiameter/Sanity.lean) shows that the hypotheses can be met,
that the conclusions can fail, and that a measure can mix t points and no more. [Main](GroupDiameter/Main.lean) pairs
each statement with its proof.

To see the idea, read [Halves](GroupDiameter/Halves.lean), [TwistedTraces](GroupDiameter/TwistedTraces.lean),
[AddingEntries](GroupDiameter/AddingEntries.lean) and [Doubling](GroupDiameter/Doubling.lean), in that order.
The paper's a_t, T_ℓ, μ̃, b_k and u are `collisions`, `fixedTuples`, `symmetrize`, `levelTrace` and `gain`.

| Paper | Lean | File |
|-|-|-|
| **Theorem 1.1**, and the title | `diameter_bound`, `cayley_diameter_bound` | Diameter |
| Definition 1.2, threshold (1) | `collisions`, `Mixes`, `PastThreshold` | Definitions |
| remarks on them | `collisions_measure_uniformity`, `collisions_count_orbits`, `threshold_order` | Collisions, Subgroups, Threshold |
| **Theorem 1.3** | `doubling_theorem`, `doubling_mixes_more` | Doubling |
| **Theorem 1.4** | `whole_group`, `third_to_whole_group` | WholeGroup |
| the factor n^O(log log n) | `diameter_from_mixing` | Diameter |
| the bound of Bochert and Jordan | `jordan_bound` | Subgroups |
| Example 1.5 | `affine_example`, `threshold_is_needed` | AffineGroup |
| Lemma 2.1, inequality (2) | `dim_le_ex_character_sq`, `trace_sq_le_ex_twisted_sq` | Halves |
| what Problem 3.1 would give | `diameter_if_logarithmic_threshold` | Diameter |
| Lemma 4.1 | `PositiveDefinite.fixedTuples_mono`, `collisions_mono`, `collisions_mul_le_min`, `collisions_mul_le_fixedTuples_sq` | Tuples |
| Proposition 5.1 | `adding_entries` | AddingEntries |
| Corollary 5.2, Lemma 5.3 | `fixedTuples_sq_le_ex_twistedTrace_sq`, `twistedTrace_le_numCycles` | TwistedTraces |
| Lemma 6.1 | `UnitaryRep.multiplicity_specht_tuples_of_le` | shared library |
| equation (7) | `fixedTuples_eq_sum_levels` | Levels |
| Lemma 7.1 | `third_of_the_points`, `exists_doublings` | Third |
| Lemmas 7.2, 7.4 | `weak_bound`, `strong_bound` | Regular |
| Lemma 7.3 | `YoungDiagram.numTableaux_le_choose_mul`, `YoungDiagram.two_pow_le_numTableaux` | shared library |
| Lemma 8.1 | `few_points_mix`, `some_walk_mixes_few_points` | FewPoints |

## Where the Lean differs from the paper

The theorems are the ones the paper states. Some intermediate steps are argued or stated differently.

- Lemma 4.1(a) is read off from the multiplicities in Young's rule.
- The mean of θ^cyc(π) is bounded by Burnside's lemma for colourings instead of by the generating function.
- In Theorem 1.3 and Lemma 7.4 the low levels are bounded one at a time against their share of the trace, so no geometric series is summed.
- In Theorem 1.4, Hölder's inequality is applied in each irreducible representation. This changes only the constant.
- Lemma 6.1 is stated with the multiplicity of each irreducible representation. Lemma 7.3(b) has an integer m.

Problem 3.1 is open and is not claimed: only the remark that a positive answer would give exp(O(log² n)) is proved.
Not formalized, and not used: the informal discussion in Section 2, the remark on Babai's conjecture in Section 3,
the consequence for transitive groups in Section 9, which rests on the work cited there, and the earlier bounds that
the paper quotes for comparison.

To check these proofs, run `python3 check.py symmetric-group-diameter` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
