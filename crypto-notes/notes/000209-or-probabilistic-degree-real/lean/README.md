# The probabilistic degree of OR, in Lean

Over any field of characteristic zero, the probabilistic degree of OR on *n* bits at error 2<sup>−ℓ</sup> is between ℓ·log₂(2*n*/ℓ)/3300 and 10·ℓ·log₂(2*n*/ℓ), for every error from 2<sup>−*n*</sup> to 1/3. Theorem 1.2, Lemma 2.1 and Theorem 5.1 are proved with their printed constants. **Nothing is assumed.** The known constructions, which the paper cites, are proved too, and Corollary 1.3 is proved without citing Srinivasan and Venkitesh.

## What to read

[Definitions](OrDegree/Definitions.lean) and [Statements](OrDegree/Statements.lean), about 180 lines together. They use Mathlib's polynomials, fields, logarithms and limits. The only things they take from the shared library are finite probability distributions (`Shared.Probability.Definitions`) and the one line that reads a string of bits as a point with coordinates 0 and 1 (`cubePoint`, in `Shared.Algebra.MvPolynomial.Defs`). [Main](OrDegree/Main.lean) proves each statement. `LowerBoundForAnyDistribution` is the quickest to check: it states Theorem 1.2 in Mathlib's terms alone, for a polynomial drawn from any probability space.

[Sanity](OrDegree/Sanity.lean) ties the definitions to Mathlib's. In particular, `pdeg_le_iff_exists_pmf` restates the probabilistic degree in Mathlib's terms alone, and `pdeg_le_of_measure` shows that an arbitrary distribution does no better than one with finite support. It also evaluates the definitions on small examples, such as OR of two bits at error 1/4, any function at error 1/2, and the cubes of Figure 2.

The project uses Lean 4.34.1 and Mathlib.

| In the paper | Statement |
|-|-|
| The least degree in Definition 1.1 exists | `MinimumIsAttained` |
| Theorem 1.2 | `LowerBound`, `LowerBoundForAnyDistribution` |
| The constructions (Section 1) | `UpperBound`, `ClassicalConstruction` |
| Θ(log *n*) and Θ(ℓ log(2*n*/ℓ)) | `Logarithmic`, `TightAtEveryError` |
| Corollary 1.3 | `LeastDegreeOfAnyFunction` |
| Lemma 2.1, and the chance of an escape | `GrowthOfSupports`, `EscapeIsUnlikely` |
| Theorem 5.1 | `OnePolynomialAtManyScales` |
| Degree *n* without error | `ExactDegree` |
| The failure modulo a prime (Section 2.6) | `BoundedModuloPrime`, `EscapeModuloPrime` |

## The proof

| Section | Module | Steps |
|-|-|-|
| 3 | [Facts](OrDegree/Facts.lean) | 3.1(a) `degree_deriv` and `support_deriv_nonempty`, (b) `support_deriv_union`, (c) `schwartz_zippel`, (d) `IsSupport.biUnion` |
| 4 | [Growth](OrDegree/Growth.lean) | 4.1 `hilbert_le`, 4.2 `ex_explained_le`, 4.3 `pr_mem_cylinder_le` |
| 5 | [Rounds](OrDegree/Rounds.lean) | 5.3 `card_not_good_le`, 5.4 `derivUnion_subset_cylinder` and `derivUnion_subset_support`, 5.6 `ex_totalLoss_le`, 5.7 `IsGood.le_μ_support` |
| 6 | [LowerBound](OrDegree/LowerBound.lean) | 6.1 `exists_small_support` |
| 1 | [Construction](OrDegree/Construction.lean) | isolating a one at each scale |
| 1, 2.6 | [Contrasts](OrDegree/Contrasts.lean) | no error, and positive characteristic: escapes from a sum `escapeProb_sum`, growth by *p*/(*p* − 1) `tendsto_growth_sum` |
| Corollary 1.3 | [AnyFunction](OrDegree/AnyFunction.lean) | many sensitive blocks, few sensitive blocks, an addressing function |

## Where Lean and the paper differ

- Lemma 2.1, the chance of an escape and Theorem 5.1 are stated for every field of characteristic zero (in `Type`, as are all fields in the statements). One lemma, that a support over such a field is a real support (`isSupport_of_charZero`), gives this and replaces the linear system in Lemma 6.1.
- The constants 10 and 16 in the upper bounds, and 3 in the chance of an escape, stand for the paper's O(·).
- Lifetimes are cut off at the last round, so that all probability is finite. The sets of Section 5.2 are defined from the lifetimes that remain after *b* rounds, so they cannot look ahead. Their parameter is the paper's *D* − κ*b*, or 0 if that is negative.
- Inner lemmas are proved in the form that is used: 3.1(a) gives the degree of a derivative and a point where it is nonzero, 3.1(d) and 6.1 give a support of low degree rather than a particular polynomial, 5.4 ends with an inclusion, 5.5(ii) asks only that the union be a support of low degree, and 5.6 is averaged over *T*<sub>*j*</sub>. Lemma 4.2 counts dimensions in the orthogonal complement, so that it shares one trace bound with Lemma 4.1.
- The proof of Corollary 1.3 uses block sensitivity and certificates, and need not match the cited one. It gives bounds of order √(log *n*)/log log *n* from below (`eventually_sqrt_div_le_pdeg`) and √(log *n*) from above (`eventually_exists_pdeg_le_sqrt`).

The rest of Section 2 is informal, and is not formalized. Neither are Figures 1 and 3, the table of escapes and the reading of (5.1) as the size of a largest durable subset, which the proof does not use. Problem 2.2 is open.

To check these proofs, run `python3 check.py or-probabilistic-degree-real` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
