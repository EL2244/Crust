# The PCP theorem by determinants, in Lean

This project proves the PCP theorem, **NP = PCP(log n, 1)** for Turing machines, by the paper's construction. Theorems 1.1 and 8.2 are proved with their printed constants (11 symbols of 184 bits, gap 2⁻⁵², degree 10, (5/ℓ)-evading directions, every j ≥ 23), and in polynomial time. **Nothing is assumed.** The algebraic-geometry codes are constructed and computed as in Appendix A. The project uses Lean 4.34.1 and Mathlib.

## What to read

To trust the result, read [Definitions](DeterminantPCP/Definitions.lean) and [Statements](DeterminantPCP/Statements.lean), about 250 lines. They use Mathlib's fields, vector spaces, determinants, rank and Lagrange interpolation. From the shared library they take Turing machines, the encoding of data on a tape, polynomial time, NP, circuits, finite distributions and the degree of a polynomial function.

To follow the proof, start with `algebraicPCP` at the end of [Construction](DeterminantPCP/Construction.lean). The paper's idea is `degreeAlong_det` in [Minors/Determinant](DeterminantPCP/Minors/Determinant.lean), and the verifier is in [Verifier/Tests](DeterminantPCP/Verifier/Tests.lean).

| Paper | Lean (namespace `DeterminantPCP`) | File |
|-|-|-|
| The PCP theorem | **`pcpTheorem`** | Main, Class/ |
| Theorem 1.1 | **`gapTheorem`** | Main, Class/Gap |
| Theorem 8.2 | **`algebraicPCP`** | Construction |
| Section 2.2, Definition 6.5 | **`minorsHaveDegreeOne`**, **`extensionByMinors`**, **`rankOneEvades`** (directions uvᵀ among all matrices, which the paper does not treat), **`symmetricRankOneEvades`** | Minors/ |
| Lemma 5.3 | `Evading.prod`, `Evading.iid`, `evading_unif` | Directions/Evading |
| Section 2.1, (5.2), Lemma 5.4 | **`evadingDirectionsMix`**, `BiasAtMost.variance_le`, `BiasAtMost.ex_mul_le`, `Evading.cond`, `EvadingLinear.bias_multiple`, `EvadingLinear.bias_nonzero_multiple`, `BiasAtMost.cond` | Directions/Mixing |
| Lemma 6.2, Proposition A.1 | **`curveCode`** | Curve/Code |
| Remark 6.3 (tensor products) | `IsSquareCode.tensor` | Curve/SquareCode |
| Section 2.3, Lemma 6.4 | **`smallSpace`**, `exists_space`, `degreeAlong_minor_blockDiagonal` | Construction, Minors/ |
| Lemma 6.6 | `CubeEquations.certificate`, `cubeEquations` | Minors/Certificate, Arithmetization/Identity |
| Lemma 7.1 | **`errorsSpread`** | Tests/Distance |
| Section 7.2, Lemma 7.2 | **`localRecovery`**, **`lowDegreeTest`** | Tests/Interpolation, Tests/LowDegree |
| Lemma 7.4 | `linearityTest` | Tests/Linearity |
| Section 8.1 | `equations_solvedBy`, `satisfiable_of_solvedBy`, `Verifier.uniformQueries`, and the definitions `equations`, `identity`, `Verifier.verifier` | Arithmetization/, Verifier/ |
| Section 8.2 | `identity_hasLowDegreeSolution`, `Verifier.completeness` | Arithmetization/Identity, Verifier/ |
| Section 8.3 | `Verifier.soundness`, `solvedBy_of_identity` | Verifier/, Arithmetization/Identity |
| Lemma A.2 | `Curve.card_fiber`, `Curve.constantCoeff_injOn_fiber`, `Curve.isUnit_of_mem_fiber`, `Curve.sum_inverse_fiber` | Curve/Torsion, Curve/Eisenstein |
| Lemma A.3 | `Curve.IsCoordinate.index_le`, `Curve.IsCoordinate.stabilizer_level_one`, `Curve.IsCoordinate.isPGroup`, `Curve.card_point_succ_le`, `Curve.IsCoordinate.pow_le_card_stabilizer` | Curve/Rate, Curve/Points, Curve/Eisenstein |
| Lemma A.4 | `Curve.AreBranches.hasWeight_of_invariant`, `Curve.AreBranches.zeros_le`, `Curve.areBranches` | Curve/Galois, Curve/Points |
| Lemma A.5 | `Curve.card_point_le` | Curve/Rate |
| Section A.4 | `Curve.isSquareCode_of_rows`, `Curve.exists_word_eq_pow`, `Curve.constantCoeff_pow_eq`, `Curve.represents_torsionMatrix`, `Curve.conjugate_iff` | Curve/Systematic, Curve/Words, Curve/Truncation, Curve/Conjugates |

The names in bold prove the statements in Statements. [Sanity](DeterminantPCP/Sanity.lean) tests the definitions: for example, the axes do not evade, the ordinary product has high degree, and the low-degree test rejects a function whose degree is too high by one.

## Where Lean and the paper differ

- **The curve.** Fact 6.1 and the Riemann–Roch theorem are not used. The vectors of Lemma 6.2 come from Proposition A.1, whose proof [Curve/Code](DeterminantPCP/Curve/Code.lean) outlines. The standard basis vectors occur in the list but need not come first. Lemmas 6.2 and 6.4 have ℓ⁵ in place of ℓ³, and the dimension of the PCP is at most 9ℓ⁵s, which gives the exponent of about 2¹²⁴ in Appendix A. The exponent of about 2⁷⁸ in Section 3.4 and the search of Remark 6.3 are not formalized.
- **Appendix A.** Lean defines the Galois group as the permutations of the series that keep every polynomial relation. Its forms also allow factors t, of weight ℓ−1, which give no new series (see the end of Section A.4). It proves Lemma A.4(a) from Newton's identities, and Lemma A.3(c) by comparing orders of vanishing, without factoring the polynomial. Its algorithm tests triples of series for conjugacy, and this gives the points and their action together.
- **Circuits** may have any gates with two arguments, so Φ has five terms where the paper, with NAND gates, has three.
- **Sections 5 and 7** are proved over every finite field. Remark 7.3 is not formalized.
- **The antidiagonal matrices** of Section 2.3, an example over a growing field that the curve supersedes, are not formalized.

To check these proofs, run `python3 check.py pcp-by-determinants` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
