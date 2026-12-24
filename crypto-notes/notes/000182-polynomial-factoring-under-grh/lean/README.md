# Factoring in time *n*<sup>O(log log *n*)</sup>, in Lean

This project proves Theorem 1.1: under the generalized Riemann hypothesis, one deterministic Turing machine factors every polynomial of degree *n* ≥ 3, over every finite field, in time *n*<sup>O(log log *n*)</sup> (log *q*)<sup>O(1)</sup>.

**GRH is the theorem's only hypothesis,** and it is stated as in the paper, for the Dedekind zeta functions of number fields. The proof uses less than this: one half-plane Re *s* > 1 − δ in which none of these functions has a zero. The theorem is also stated in that form. The known results that the algorithm relies on are proved as well: Huang's construction of roots of unity and nonresidues, root extraction, and Berlekamp's reduction. The project uses Lean 4.34.1 and Mathlib, and no axioms but `propext`, `Classical.choice` and `Quot.sound`.

## What to read

For Theorem 1.1, read the first half of [Definitions](PolynomialFactoring/Definitions.lean) and the first two statements in [Statements](PolynomialFactoring/Statements.lean), about 70 lines. They take the multitape machine and the coding of lists from `Shared.Complexity.Definitions.TuringMachine` and `Encoding`, and everything else from Mathlib. The other statements also use the second half of Definitions, or [the schemes conjecture](PolynomialFactoring/Schemes/Definitions.lean).

| Paper | Statement | Theorem |
|:-|:-|:-|
| Theorem 1.1 | `Factoring` | `factoring` |
| Section 9: a zero-free half-plane is enough | `FactoringFromHalfPlane` | `factoring_from_half_plane` |
| Theorem 8.4: a closed configuration of width *C* log log *n* tells all its points apart. This assumes nothing. | `NeverStuck` | `never_stuck` |
| Section 7: the same at constant width would give polynomial time under GRH | `PolynomialTimeAtConstantWidth` | `polynomial_time_at_constant_width` |
| Section 7: so would the schemes conjecture | `PolynomialTimeUnderSchemesConjecture` | `polynomial_time_under_schemes_conjecture` |

The last two statements start from open questions, and conclude only that some machine exists. The proofs show that it runs the procedure of Section 9: `factorsInTime_of_width` gives every bound on the time, and by `SchemesConjecture.constant_width`, a constant width is enough under the schemes conjecture.

[Examples](PolynomialFactoring/Examples) tests the definitions. The zeta function of a number field has exactly one continuation, and over the rationals the hypothesis is Mathlib's `RiemannHypothesis`. Any finite field can be given as input, a polynomial can be recovered from its written form, and a bound on the time is at least a fixed root of the degree. The configuration that tells all tuples apart is closed at every width. The orbits of the symmetric group are stuck at width five but not closed at width six. Both conditions of Definition 8.2 are needed, at each width. There are schemes with and without a matching.

## Following the proof

[Main](PolynomialFactoring/Main.lean) is a guide to the folders. From there, [NeverStuck](PolynomialFactoring/NeverStuck.lean) and [Group/VectorSpace](PolynomialFactoring/Group/VectorSpace.lean) put the argument together in a page. Sections 10 to 14 argue by contradiction, and the assumption they refute is `Coloring`: none is deep (`Coloring.depth_lt`), and we know of no example of any depth. None of the five statements above mentions it.

| Paper | Lean | Folder |
|:-|:-|:-|
| Theorem 9.1, the analysis | `exists_continuation`, `prime_ideal_theorem`, `exists_small_prime` | `Zeta` |
| Theorem 9.1, the algorithm | `finds_factorization_cyclotomic`, `finds_nonresidue`, `hasNonresidues`, `exists_machine_for_nonresidues` | `Nonresidues` |
| Lemma 9.2, for sets of fewer than *p* points | `exists_split_of_permutation` | `Arithmetic` |
| The procedure of Section 9 | `counting_rule`, `permutation_rule`, `recursion_rule`, `exists_split` | `Algorithm` |
| Lemma 8.3 | `widthSuffices_of_lt` | `Examples` |
| Lemma 8.5 in terms of depth, Lemma 10.1 and Assumption 10.2 | `neverStuck_of_depth_lt`, `IsClosed.large`, `few_named`, `IsUnsplit.staysRegular`, `Coloring` | `Rank` |
| Lemmas 10.4 and 10.7 | `few_types`, `exists_nat_near_dim`, `Invariant.pow_rk_le`, `card_le_of_rk_le`, `determines_of_rk_eq_zero`, `eq_of_few_blocks`, `Same.rk_eq_one` | `Rank` |
| Propositions 11.3 and 11.4, and Corollary 11.5 | `Quasirandom.exists_correlated`, `rigid`, `mixing` | `Mixing` |
| Lemma 11.6, Corollary 11.7 and Proposition 12.1 | `exists_canonicalBase`, `meet_of_third_line`, `exists_group` | `Group` |
| Section 13 | `exists_least_subgroup`, `exists_commGroup`, `exists_vectorSpace` | `Group` |
| Lemmas 14.1 and 14.2 | `Stabilizes.sub`, `exists_form_of_quadruple`, `IsForm.vanishes_of_finer`, `IsNewForm.card_forms_sq_le` | `Linear` |
| Lemma 14.4 and Proposition 14.5 | `invariant_of_correlation`, `inverse_theorem` | `Linear` |
| Lemmas 14.6 and 14.7, and the final contradiction | `HasSparseSet.finer`, `HasSparseSet.square`, `exists_start`, `depth_le_of_hides` | `Linear` |

## Differences from the paper

The route is the paper's. These are the main differences of detail.

- Theorem 9.1, which the paper only cites, is proved from the zero-free half-plane. The proof bounds the zeta function on just one disc, and so does without the functional equation. It takes a Gauss sum where the paper's remark takes Gaussian periods.
- An implicit set is the set of roots of a polynomial modulo *p*, not an algebra with structure constants. To make room for these sets, all of the field is searched when *p* ≤ *n*<sup>O(log log *n*)</sup>.
- The constants of Sections 10 to 14 are explicit, and are not always the paper's. Short tuples have length up to 2<sup>1000</sup>, and η is about 2<sup>−1021</sup>. Long tuples are never parameters: they are fixed one short tuple at a time, and the `depth` of a `Coloring` counts how often this can still be done.
- The second half of Lemma 10.1 is proved when no point is definable at first, and Proposition 11.3 only for points. Proposition 11.4, whose first two steps are argued differently, is then carried from points to other objects.
- In a vector space the least subgroup of Lemma 13.1 is called the `core`. The formal version of Lemma 13.2 passes to the subgroup *F* and not to the least one. The vector space is found as a subgroup of an abelian group, whereas the paper's Proposition 13.3 takes a quotient.
- Lemma 14.1 goes from one additive quadruple of rank three to a form plus a constant, which the proof of Proposition 14.5 shows to be zero. It is proved without making functionals into objects. Lemma 14.2 is proved without the field of endomorphisms.
- Lemmas 14.6 and 14.7 say that there is a set of the given density (`HasSparseSet`), without naming it. The final count rounds the factor 1 + ε of Lemma 14.6 up to 1.1: a new form undoes at most one squaring of the density, and counts for two.

To check these proofs, run `python3 check.py polynomial-factoring-under-grh` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
