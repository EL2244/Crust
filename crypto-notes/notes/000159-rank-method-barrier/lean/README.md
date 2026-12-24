# A barrier for rank methods against arithmetic circuits, in Lean

Every theorem and corollary of the paper is proved here, with the paper's constants and in every characteristic. Only
Corollary 8.4 is partly in a weaker form, described below. Nothing is assumed. The proofs use Lean 4.34.1 and Mathlib.

The headline is `programs`. Over an infinite field, under any matrix of degree at most *a* in the coefficients, some form with
a branching program of width 96 κ *n d*⁶ has at least 1 − δ of the maximal rank.

## What must be read

`RankBarrier/Statements.lean` has the results, and `RankBarrier/Definitions.lean` has rank methods, the models of computation
and the barrier. The two files use three notions from the library `shared`: `ArithCircuit` (in `Shared.Complexity.Definitions.ArithCircuit`), and `IsMultilinear` and `HasDegreeLE` (in `Shared.Algebra.MvPolynomial.Defs`). Everything else comes from Mathlib.

`RankBarrier/Sanity.lean` tests the definitions: the non-commutative polynomials are Mathlib's free algebra, the models compute
only what they should, each space has members that need circuits of exponential size, Nisan's matrix excludes non-commutative
branching programs of exponential width, the Hessian shows that the factor 2*n* + 6 cannot go below *n*/2, and a concrete
class of programs is not a barrier.

## From the paper to the Lean

| Paper | Theorem | Module |
|-|-|-|
| Front page: 99%, and between 49% and 50% modulo 2 | `ninety_nine_percent`, `forty_nine_percent_modulo_two`, `half_modulo_two` | `FrontPage` |
| Front page: a column times a row; one product | `column_times_row`, `one_product_any_target` | `FrontPage` |
| Programs are small circuits and determinants | `circuit_and_determinant` | `Introduction` |
| Adding ranks has gap 1/2 | `adding_ranks` | `Introduction` |
| No superpolynomial bound for circuits or for the permanent | `no_superpolynomial_bound`, `no_superpolynomial_determinant` | `Introduction` |
| No bound at depth four that lifts | `no_bound_that_lifts` | `Introduction` |
| Abstract: one product | `one_product` | `Circuits.OneProduct` |
| Targets that are not homogeneous | `all_polynomials`, `all_polynomials_determinant` | `Circuits.Inhomogeneous`, `FrontPage` |
| Theorems 1.1 and 4.1 | `programs`, `one_third` | `Programs` |
| Corollary 1.2 | `permanent` | `Permanent` |
| Lemma 3.1 | `exists_rank_add_rank_le`, `flanders` | `Tools.Flanders` |
| Lemmas 3.2 to 3.4 | `exists_splitting`, `two_orders`, `Splitting.exchange`, `Splitting.move` | `Tools.TwoOrders` |
| Lemma 3.6 | `RankRatioLE.image`, `.image2`, `.sums` | `Tools.RankRatio` |
| Proposition 4.2 | `rankRatio_column_row` | `Programs.ColumnRow` |
| Theorem 5.1 | `amplification` | `Amplification` |
| Proposition 5.2 | `small_exponents_le_of_large_char`, `small_exponents_le_of_pos_char` | `Amplification.Progress` |
| Lemma 5.3 | `RankRatioLE.extension` | `Amplification.Extension` |
| Theorem 6.1 | `circuits`, `formulas`, `depth_four` | `Circuits` |
| Proposition 6.2 | `rankRatio_tuple_products` | `Circuits.OneProduct` |
| Theorem 7.1 | `restricted_circuits` | `Restricted` |
| Proposition 7.2 | `rankRatioLE_wordProducts` | `Restricted.Products` |
| Proposition 7.3 | `Slots.rankRatioLE_outputs`, `Slots.derives_output`, `RecursionDesign.isEasyCone` | `Restricted.Recursion`, `Restricted.Size`, `Restricted` |
| Proposition 8.1, and its use for programs and circuits | `high_degree_or_tiny_gap`, `width_must_grow`, `size_must_grow` | `Limits.TinyGap`, `Limits.Width`, `Limits.Size` |
| Corollary 8.2 | `lists` | `Limits` |
| Section 8.3: forms that vanish at a point | `vanishing_at_point` | `Limits` |
| Lemma 8.3 | `IsPolyMap.le_average_rank` | `Limits.Grid` |
| Corollary 8.4 | `random_program`, `random_parameters` | `Limits.Programs`, `Limits` |
| Theorem 8.5, and its sharpness | `finite_fields`, `finite_fields_sharp`, `finite_fields_sharp_for_circuits` | `Limits`, `Limits.Sharp`, `Limits.Size` |
| Lemma A.1 | `eventually_equations_sweep` and its neighbours | `Amplification.GenericLine` |
| Lemma A.2 | `VariesSlowly.exists_contains_derivatives` | `Amplification.Derivatives` |

The lemmas and propositions are stated in the form in which they are used. Lemma 3.1(a), for instance, is stated for *M*₀ + τ*M*₁ and one value of τ, Lemma 3.3 for bilinear terms and Lemma 3.6(b) for one bilinear map, and Proposition 7.3 gives a small circuit for each output.
To see the idea, read `Tools.TwoOrders`, `Programs.ColumnRow`,
`Programs` and `Amplification`, in that order.

## Where the Lean differs

* Each gate of a circuit takes two operands, and the size of a circuit is its number of gates, whereas the paper counts edges. The two agree up to a constant
  factor. The matrices of a branching program are padded to be square.
* Corollary 8.4 is explicit for branching programs. For the other models the statement gives one polynomial family of easy
  polynomials, and does not say how many parameters it has or how they enter the circuit.
* Proposition 8.1 is applied to circuits through a simpler universal circuit than Raz's. Its degree in the parameters is
  exponential, which is enough because only the logarithm of the degree enters *D*.
* There is no Smith normal form: the exponents are counted by dimensions of spaces of solutions modulo *tʲ*.
* Lemma A.1 is proved for the linear equations of the limit graph, so no Plücker coordinates or minimal bases are needed.
  Characteristic zero is then the case of first derivatives in the same argument.
* In the recursion of Section 7, the Lean allows the same loss at every level. This gives the size κ (*nd*)^O(1) of Theorem 7.1,
  but not the particular exponents that its printed proof mentions.

These remarks are not formalized: the ceilings for tensor and Waring rank; the published depth reduction, which explains why
the bound at depth four would lift; and the failure of Corollary 8.2 over finite fields.

To check these proofs, run `python3 check.py rank-method-barrier` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
