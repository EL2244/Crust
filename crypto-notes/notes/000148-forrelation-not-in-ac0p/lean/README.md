# Forrelation is not in AC⁰[p], in Lean

These files prove the four theorems of the introduction of [the paper](../forrelation-not-in-ac0p.pdf), with its exponents and its constant 2·10⁸:

- an AC⁰[*p*] circuit for Forrelation has size exponential in a power of *N*, although a constant number of quantum queries suffices;
- relative to one oracle, BQP is not contained in the polynomial hierarchy with counting modulo *p*, for any prime *p*;
- Forrelation has probabilistic degree Ω(*N*<sup>1/8</sup>) over every field, and Ω(*N*<sup>1/6</sup> / log<sup>1/3</sup> *N*) modulo a prime;
- a Boolean function of degree *d* has level-two sum at most 2·10⁸ *d*³ (4 + log *d*).

They use Lean 4.34.1 and Mathlib, and nothing is assumed. Gaussian interpolation, the approximation of Razborov and Smolensky, the uniform quantum circuit and the diagonalization are all proved, here or in the shared library, from Lean's three standard axioms.

## What to read in order to trust it

Read [Definitions](Forrelation/Definitions.lean) and [Statements](Forrelation/Statements.lean), under 200 lines together. Besides Mathlib, they use the shared library's definitions of circuits, oracle machines, quantum algorithms, finite distributions, the degree of a function and Fourier coefficients. [Sanity](Forrelation/Sanity) shows that the circuits and polynomials of the lower bounds exist, that level-two sums are unbounded when the degree is, and that the hierarchy contains the library's PH, so that the theorem of Raz and Tal follows (`raz_tal`).

## Finding the paper in it

| Paper | Lean | File |
|:-|:-|:-|
| **Theorem 1.1**, and the title | `circuit_lower_bound`, `exponential_size` | [LowerBounds](Forrelation/LowerBounds.lean) |
| **Theorem 1.2** | `oracle_separation`, `oracle_separation_randomized`, `oracle_separation_stacked` | [Oracle](Forrelation/Oracle.lean) |
| **Theorem 1.3** | `degree_over_every_field`, `degree_modulo_prime` | LowerBounds |
| **Theorems 1.4 and 8.2** | `level_two_bound`, `level_two_bound_for_projections` | [Projections](Forrelation/Projections.lean) |
| The quantum algorithm | `one_query`, `constant_queries` | [Quantum](Forrelation/Quantum.lean) |
| Lemmas 3.2 and 3.3, level one | `surplus_is_small`, `fixing_a_bit_costs`, `level_one_bound` | Score/Surplus, Score/OneBit |
| Lemmas 4.1 and 10.2 | `Triangular.dim_W`, `dim_M`, `dim_W_inf_W`, `dim_M_inf_M`, `loss_eq` | Pairs/Minors |
| Lemma 4.2, on overlaps | `unordered_overlap_le`, and `total_overlap_le` for ordered pairs | Pairs/UnorderedOverlaps, [Pairs/Overlaps](Forrelation/Pairs/Overlaps.lean) |
| Lemma 5.1 | `Profile.hasDerivAt_gen` | Pairs/GeneratingFunction |
| Proposition 5.2 | `levelTwoWithin_accepts` | [Score](Forrelation/Score.lean) |
| Lemma 6.1 | `biasedMean_sub_multilinear`, `sum_abs_biasedMean_difference_le` | Fooling/BiasedBits |
| Lemma 6.3 | `lt_ex_forr`, `le_pr_forrelated_yes`, `pr_unif_not_no` | [Fooling](Forrelation/Fooling.lean), Background/Hadamard |
| Fact 6.4, and Lemma 6.5 for the function of Lemma 6.1 | `hasDerivAt_integral_blend`, `LevelTwoWithin.fooled` | Background/Interpolation, Fooling |
| Theorem 6.6 | `forrelated_distribution`, `advantage_polynomial_le`, `advantage_boolean_le` | LowerBounds, LowerBounds/Advantage |
| Fact 6.7 | `InSizeDepth.razborov_smolensky` | Shared library, Complexity/Boolean/Smolensky |
| Its use for a promise problem, with error 1/3, and the advantage of a circuit | `probDegreeLE_of_circuit`, `advantage_circuit_le` | LowerBounds/ProbabilisticDegree, LowerBounds/Advantage |
| Proposition 10.5 | `Averaging.total_sigma_le`, `total_tau_le`, `total_kappa_le` | [Pairs](Forrelation/Pairs.lean) |
| Lemma 11.2 | `Admissible.abs_coeff_piece_le` | Projections/GradedPieces |
| Lemma 11.7 and (11.5) | `LowDegreeProjection.ψ_one`, `effect_stage_zero`, `ψ_sub_ψ`, `value_le_average` | Projections/Scales, Projections/Frullani |

To see the idea, start with Pairs and go on to Score.

## Where it differs from the paper

Two statements are a little stronger: negations are free in circuits, and Theorem 1.4 holds over every field. Two say only what the paper goes on to use. `forrelated_distribution` speaks of some distribution, and the two theorems beside it speak of the paper's. Proposition 5.2 gives a function Ψ for each polynomial and its restrictions. The proofs differ as follows, so their intermediate constants are not the paper's.

- Sections 4–5 and 9–10 are done once, for the submatrices of a single triangular matrix. Parts I and II are two applications, and the shift ℓ₀ is not needed.
- Pairs are ordered, so squares replace the binomial coefficients and the exterior square. The version of Lemma 4.2 with squares is a little weaker, and it is what the later proofs use. This version and the bounds that depend on it, such as those for σ and τ in Proposition 10.5, are stated over an infinite field, and the theorems pass to the algebraic closure.
- The parameters are changed so that each of the three operators is one partial derivative. Their ranges are different, and their densities are tent-shaped.
- Cauchy–Schwarz replaces Mehler's formula, and a sum over dyadic intervals replaces Frullani's integral, so that (11.5) is an inequality.
- The uniform circuit for BQP repeats Aaronson's algorithm with two queries, which needs no controlled Hadamard gates.
- Baire's category theorem replaces the construction of the oracle in stages.

Remark 6.8 on C₌P, Example 8.1, the remarks of Section 7, and the known equality of the hierarchy with BPP<sup>Mod*ₚ*P</sup> are not formalized. The separation from that class is proved directly, as is the separation from the hierarchy built with oracles instead of quantifiers.

To check these proofs, run `python3 check.py forrelation-not-in-ac0p` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
