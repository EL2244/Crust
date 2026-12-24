# Partition rank is linear in analytic rank, in Lean

For *k* ≥ 2, every *k*-linear form over a finite field satisfies arank *T* ≤ prank *T* ≤ (2*k*)^(2*k*) · arank *T*. This is
proved with the paper's constants, together with the constant 2^(*O*(*k*)), both corollaries, the peeling of a matrix
and the exponential lower bound on the constant. The first inequality, which the paper quotes from Kazhdan–Ziegler and
Lovett, is proved here too. The project uses Lean 4.34.1 and Mathlib, and assumes nothing beyond Lean's three standard
axioms.

## What to read

To trust the results, read [Definitions](PartitionRank/Definitions.lean) and [Statements](PartitionRank/Statements.lean),
about 230 lines. They depend on Mathlib alone, and a form is Mathlib's `MultilinearMap`. The proofs also use our shared
library, for finite probability, entropy, and some facts about ranks and polynomials.

To follow the proof, start at [Halving](PartitionRank/Halving.lean), which is one round of peeling, and at
[Finish/Repeat](PartitionRank/Finish/Repeat.lean), which sums the rounds and moves to the extension field.

| Paper | Statement | Proved in |
|-|-|-|
| Theorem 1.1 | `Main`, `MainLargeField`; with neither rank in it, `BiasedFormsAreShortSums` | Main |
| Proposition 7.3 | `ExponentialConstantSuffices` | Main, Finish/Multiplication |
| arank ≤ prank | `AnalyticRankLePartitionRank` | Main, Forms/Products |
| the two ranks, and (1.1) | `PartitionRankIsAttained`, `BiasFormulas`, `BilinearRanks` | Main, Forms/Bias, Examples/Ranks |
| Section 2.1, peeling a matrix | `PeelingAMatrix` | Examples/Peeling |
| Section 2.6, the lower bound 2^(*k*−2), at every rank | `ConstantIsExponential`, `ExponentialAtEveryRank` | Examples/Ranks, Examples/Diagonal |
| Corollary 8.1 | `DirectSums` | Consequences/DirectSums |
| the Gowers norm | `GowersFormulas` | Consequences/Gowers |
| Corollary 8.2 and the remark after it | `InverseTheoremForPhases`, `BiasedPolynomials` | Consequences/Phases |

| Paper | Step | File |
|-|-|-|
| Section 2.1, the corner has rank ≤ *r*/*q* | `card_mul_rank_corner_le` | Examples/Peeling |
| Section 2.6, Naslund's lemma | `card_le_of_diagonal` | Examples/Diagonal |
| Section 3, a form as a map | `arank_curryRight`, `prank_le_prank_curryRight` | Forms/AsMaps |
| Lemma 3.1(a) | `Map.IsRestriction.prank_le`, `Map.IsRestriction.arank_le` | Multilinear/Maps |
| Lemma 3.1(b) | `pr_zero_le_pr_leadingPart_zero` | Multilinear/Zeros |
| Definition 4.1 | `defect` | Taylor/Derivatives |
| Proposition 4.2 | `taylor_decomposition` | Taylor/Decomposition |
| Lemma 5.2 | `solutions_nearly_fill` | Solutions/BoundedDegree |
| the random family, (6.2) and (6.4) | `IsFamily`, `exists_isFamily` | Halving/Family, Halving/Construction |
| Lemma 6.2 | `IsFamily.stepRank_le` | Halving/Ranks |
| Lemma 6.3 | `Tensor.isRestriction_derivative`, `Tensor.sum_rank_system_le` | Halving/EnlargedSystem |
| the defect is small | `IsFamily.excess_add_defect_le` | Halving/Defect |
| Proposition 6.1, halving on average | `halving` | Halving |
| Proposition 7.1 | `Map.prank_le_of_large` | Finish/Repeat |
| Lemma 7.2 | `Tensor.arank_baseChange_le`, `Tensor.prank_le_baseChange` | Finish/Extension |
| Proposition 7.3, Step 1 | `Multiplies`, `Tensor.mul_arank_baseChange_le` | Finish/Multiplication |
| Proposition 7.3, Steps 2 and 3 | `Multiplies.of_basis`, `.interpolate`, `.groups`, `.of_card_le`, `.exponential` | Finish/Multiplication |

[Sanity](PartitionRank/Sanity.lean) shows that, on arrays of coefficients, the partition rank agrees with Naslund's, and tests the definitions on small cases, such as *x*² + *y*² modulo 3.

## Where Lean and the paper differ

- The bias is defined as Pr[*T* = 0] − Pr[*T* = 1], and is proved equal to both expressions in (1.1) (`BiasFormulas`).
  The bias of an ordinary polynomial is |E χ(*P*)|, as in Section 8.2.
- The Gowers norm is defined for all functions, by multiplicative derivatives, and is proved equal to the mean over
  cubes and to the paper's formula (`GowersFormulas`). Section 8.2 is proved for degree at most *k*.
- In Lemma 3.1(b), a multiaffine map is by definition a sum of multilinear terms.
- Section 4 uses polynomials in place of power series, by stopping Newton's iteration once it is exact on *R*.
- For (4.3), and for the equality between the partition ranks of a form and of its map, only the inequality that is used is proved.
- Lemma 5.1 is neither needed nor proved. The grid argument of Lemma 5.2, applied to the space of products *Lf*, counts
  the equations without generic rank. Lemma 5.2 then asks for 2*B* ≤ *Q*, which the paper's degrees satisfy.
- `IsFamily` states (6.2) at *α* + *e*, and (6.4) conditioned on *u* and on the *p̂*<sub>*j*</sub> with *j* > *i*; this is the function of *Y*<sub>*i*</sub> that the argument uses.
- Where the paper chooses bases (the random family, Lemmas 6.2, 6.3 and 7.2, and Step 1 of Proposition 7.3), all the
  spaces are padded to the same dimension (`Map.exists_tensor`). Propositions 6.1, 7.1 and 7.3 and the theorem are for
  arbitrary finite-dimensional spaces.
- The recursion of Proposition 7.3 is carried out with the bound *h*(*d*) ≤ 54(*d* − 1) for *d* ≥ 2. This gives the constant *A* = 56 (`Map.prank_le_two_pow_mul_arank`), which is below (2*k*)^(2*k*) once *k* > 2^27.

## What is left out

Three remarks rest on theorems quoted from other authors: the first paragraph of Section 8.1 (partition rank is stable
under field extensions and comparable to geometric rank) and, in Section 2.6, the constant exp(*O*(*k* log log *k*)),
which Proposition 7.3 improves, and the remark on the determinant. Also left out are the asides (slice rank for
*k* = 3, 2*r* products over a large field, smooth zeros after Definition 4.1) and the small illustrations of Section 2,
such as diag(*a*, *b*, *a* + *b*).

To check these proofs, run `python3 check.py partition-rank-vs-analytic-rank` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
