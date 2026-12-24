# Statistical Difference is in SZK for all constant thresholds, in Lean

Every theorem and corollary of the paper is proved, with running times on Turing machines and with SZK defined by interactive proofs and simulators. Nothing is assumed. The paper quotes the completeness theorems of Sahai and Vadhan and of Goldreich and Vadhan. Both are proved in the shared library, and the theorem of Goldreich and Vadhan is proved here to hold relative to every oracle. The project uses Lean 4.34.1 and Mathlib.

## What to read

Paths are under `StatisticalDifference/`, unless they begin with `Shared/`. To trust the results, read `Statements.lean` and `Definitions.lean`, and `Definitions/Oracles.lean` for the last four statements. They rest on Mathlib and on the shared definitions: distributions and entropy in `Shared/Probability`; `ZeroKnowledge`, `StatisticalDifference`, `Algorithms`, `Attackers`, `Levels` and `Queries` in `Shared/Cryptography/Definitions`; and `TuringMachine`, `PolyTime`, `Oracle`, `Promise`, `Netlist`, `Bits` and `Encoding` in `Shared/Complexity/Definitions`.

`Constant.lean` shows the idea. It derives the main theorem from three steps: distance and information are both averages (`Idea/Bias`), a V can be built out of U's (`Constant/Density`), and entropies can be subtracted (`Constant/Combination`). The rest follows from the completeness of Entropy Difference.

| Paper | Lean | File |
|:-|:-|:-|
| Theorem 1.1, and polarization | `constant_thresholds`, `completeness`, `constant_polarization` | `Constant` |
| Informations approximate the distance | `distance_from_informations` | `Constant` |
| (2.1), (2.2), Table 1 | `statDist_eq_ex_abs`, `hasSum_φ`, `table_one` | `Idea/` |
| Section 2.3: thresholds 0.6 and 0.4 | `two_informations`, `about_a_thousand_samples` | `Idea/Example`, `Oblivious` |
| Section 2.5: an oblivious reduction | `oblivious_reduction` | `Oblivious` |
| Theorem 3.1 | `ReducesTo.inSZK`, `statisticalDifference_complete`, `statisticalDifference_polarizable` | `Shared/Cryptography/ZeroKnowledge/` |
| Theorem 3.2 | `entropyDifference_complete` | `Shared/Cryptography/ZeroKnowledge/` |
| Theorem 3.2 with an oracle, stated for samplers | `inSZKWith_iff_entropy_gap` | `Oracle/Completeness` |
| Lemmas 3.3, 3.4 | `exists_circuits_of_combination`, `mem_informationSpan_of_even` | `Constant/` |
| Theorem 4.1 and its consequences | `laconic_proofs`, `laconic_characterization`, `one_bit_suffices` | `Laconic` |
| Lemma 4.2 | `mem_mixtureSpan_of_continuous` | `Laconic/Density` |
| Theorem 5.1, Corollary 5.2 | `reduction`, `polarization` | `UpperBound` |
| Corollary 5.3, and gaps of order 1/log n | `shrinking_gap`, `logarithmic_gap`, `near_one_half` | `UpperBound` |
| Corollary 5.4, and the dichotomy after it | `oracle_separation`, `oracle_dichotomy`, `oracle_small_gap`, `oracle_near_one_half` | `Oracle` |
| Lemma 6.1, and (6.1) | `sum_roundedVCoeff`, `le_roundedV_of_R_le`, `le_ex_roundedV`, `ex_roundedV_le` | `UpperBound/Polynomial` |
| Lemma 6.2 | `abs_levelWeight_le`, `abs_sum_levelWeight_mul_φ_sub_le` | `UpperBound/Interpolation` |
| The cost in queries | `black_box_reduction`, `black_box_polarization` | `BlackBox/` |
| Theorem 7.2, and for polarization | `reduction_lower_bound`, `polarization_lower_bound`, `polarization_lower_bound_away` | `LowerBound` |
| Lemmas 7.3 to 7.7 | `exists_equal_even_moments`, `exists_momentsMatch`, `negMulLog_affine`, `ex_abs_tableDistance_sub_le`, `abs_ex_outputEntropy_sub_le` | `LowerBound/` |

Several theorems test the definitions. With the empty oracle the relativized class is SZK (`Oracle/Sanity`), circuits with oracle gates include the ordinary ones (`Oracle/Plain`), the mutual informations and their combinations are those of Table 1 (`Idea/Pairs`), R < 1 is the condition α² > β (`Exponent`), an oblivious reduction needs a sample, some problem is not in SZK and has no laconic proof, and the hypotheses of Theorem 4.1, of Corollaries 5.3 and 5.4 and of both lower bounds can be met (`Sanity`).

## Where Lean and the paper differ

- SZK is defined with the honest verifier, as by Sahai and Vadhan. That all verifiers give the same class (Goldreich, Sahai and Vadhan) is neither proved nor used.
- The lower bound for polarization has the factor 1/300, where the paper says "up to constant factors".
- The oblivious and black-box reductions are built from combinations of mutual informations, as the machine's circuits are, but are stated on their own.
- Lemma 3.3 takes the numerators of the noise levels in unary.
- The lemmas of Sections 6 and 7 are proved in the versions that the theorems require, mostly with different constants. A single inequality handles both cases of Lemma 6.1. Lemma 6.2 is stated for polynomials bounded by 1 on [−1, 1], so that no bound on ‖f‖ is needed from Lemma 6.1. The polynomial and the weights are computed within the exponential time that Theorem 5.1 allows, whereas the two lemmas have polynomial time. Lemma 7.5 uses the series of φ instead of an integral, and the oracle of Corollary 5.4 comes from Baire's theorem rather than from stages. The comment at the top of each file describes its route.
- Left out are the computed combination for 0.51 and 0.49, and the quoted results that no proof uses, such as the bound of Holenstein and Renner and membership in AM ∩ coAM.

To check these proofs, run `python3 check.py statistical-difference-in-szk` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
