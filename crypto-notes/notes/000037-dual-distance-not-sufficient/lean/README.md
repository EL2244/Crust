# Formal proofs

This project proves both theorems of the paper in Lean 4.34.1 with Mathlib, with nothing assumed. *Easy* is stated with Boolean circuits of polynomial size, and *explicit* with a Turing machine that writes the matrix down in polynomial time.

| Paper | Statement |
|:-|:-|
| The rank is at most the number of flips | `RankAtMostFlips` |
| **Theorem 1.1**, with the expansion of Remark 5.3 and a test that needs no advice | `EasyWithLargeDualDistance` |
| **Theorem 1.2** | `EasyOnExpanders` |
| An easy family is solved with advantage 1 − 2<sup>−Ω(M)</sup> at any smaller rate | `EasyImpliesBroken` |
| Neither dual distance nor expansion makes noisy XOR hard | `DualDistanceIsNotEnough`, `LinearDualDistanceIsNotEnough`, `PolynomialExpansionIsNotEnough`, `ExpansionIsNotEnough` |
| Assumption 6 of Applebaum et al. fails over 𝔽<sub>2</sub> | `NotExponentialInDualDistance` |
| Assumption 22 of Ishai et al. fails on some expanders | `ExpansionDoesNotHideTheRate` |
| Expansion by more than k/2 gives dual distance, and k − 1 + 1/D is the limit on sets of D equations when M ≥ N | `ExpansionGivesDualDistance`, `ExpansionIsNearlyOptimal` |
| Proposition 6.4 | `ExpandersWithMultipliers` |

Each is proved by the theorem with the same name in lower case, such as `easy_on_expanders`. The check replays the proofs in the kernel and allows only the three standard axioms.

## What to read

To trust the results, read `DualDistance/Definitions.lean` and `DualDistance/Statements.lean`, about four pages together. They take fields, matrices, rank, linear independence and Hamming weight from Mathlib, and circuits, Turing machines, finite probability, noisy linear equations, linear codes and expansion from the shared library. `Sanity.lean` tests the definitions: the dual distance is that of coding theory, independent equations are hard, every family is hard at noise rate 1/2, no infinite family is easy above it, and no family of the kind in the theorems expands by more than k − 1.

To see the argument, start from `Explicit.lean` and `Expander.lean`, which put the two theorems together from these steps.

| Paper | Lean | File or folder |
|:-|:-|:-|
| Lemma 3.1 | `System.IsRankTest.syndromeRank_le`, `ex_syndromeRank_le_ex_binomial` | `RankTests` |
| The rank test is a small circuit | `hasCirc_rank_syndrome` | `RankTests/Circuits` |
| Lemma 3.2 | `HeavyOnBlocks.kernelMoment_le` | `RankTests/FullRank` |
| Lemma 4.1 | `Curve.card_zeros_le`, `Curve.sum_eq_zero`, `Curve.exists_polynomial` | `Interpolation/Zeros`, `Sums` |
| Proposition 4.2 | `Steps.interpolate` | `Interpolation` |
| Lemma 5.1 | `Explicit.noShortCycle`, `dualDistanceAtLeast`, `size_bounds` | `Explicit/Girth` |
| Proposition 5.2 | `Explicit.le_dim_lowWeight` | `Explicit/Multipliers` |
| Remark 5.3 | `Explicit.polynomiallyExpanding`, `exists_short_check`, `not_linearDualDistance` | `Explicit/Family`, `ShortCheck` |
| Proposition 6.1 | `exists_siteGraph` | `Expander/Graph` |
| Lemma 6.2 | `Skew.exists_series` | `Expander/Graph/Product` |
| Lemma 6.3 | `SiteGraph.ContractsSmallSets.nonempty_wiring` | `Expander/Draw` |

## Where the Lean differs from the paper

The theorems ask a little more of a family than the paper does: N ≤ M, bounded stars, and sizes with only polynomial gaps. The conjectures that we refute have a weak conclusion, namely that circuits of polynomial size cannot have advantage tending to 1. The assumption of Ishai et al. implies it by `NearbyRatesHard.weaklyHard`.

Some steps are proved only in the form that is used. Lemma 3.1 is for words of bits, with y′ = As in part (a), Lemma 6.2 gives some bounded type in place of (1, 1), and Lemma 6.3 records only the total number of variables. The Moore bound for irregular graphs, which the paper cites, is proved in the shared library with a weaker constant. Proposition 4.2 uses finite products and truncated polynomials in place of power series. A few other proofs take another route or, in the constructions, other constants, as the opening comments of their files explain.

Some steps of the constructions are more general than the paper's. Lemma 4.1(c) has no upper limit on the weight, Proposition 4.2 is for any finite algebra, the argument for expansion in Remark 5.3 is for any arity (`System.exists_expanding`), and Lemma 6.3 is for any graph that contracts small sets.

## What is left out

Neither theorem rests on any of these.

- **The toy.** The test of the addition table up to noise rate 3/16 and its parity checks of four equations are not stated. Theorem 1.1 needs only the lower bound `Explicit.le_dim_planeMultipliers` on its number of multipliers.
- **The introduction's numerical illustrations** of the constants in its proofs: stars of 2<sup>18</sup> equations, a dual distance of about N<sup>1/216</sup>, and a noise rate below 2<sup>−1000</sup>.
- **The introduction's remarks on splitting** long equations into equations in three variables.
- **Background due to others:** the bias of a long parity check, the expansion of random systems, the lower bound for sum-of-squares algorithms, and the earlier easy expanders.

To check these proofs, run `python3 check.py dual-distance-not-sufficient` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
