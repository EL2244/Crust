# Fourier growth of polynomials, in Lean

These files prove the paper's results with the paper's constants: the bound (11*d*²)<sup>*k*</sup> over every field, the bound for circuits, the generators, and that Forrelation and its ℓ-fold variant are hard for the circuits and easy for quantum computers. They use Lean 4.34.1 and Mathlib, and assume nothing. Derived categories and t-structures come from Mathlib. The classification of barcodes is proved here, along with the parts of two published theorems that Section 6 uses: the polarizing random walk and the lower bound of Bansal and Sinha.

To trust the result, read the [statements](FourierGrowth/Statements.lean) and the [definitions](FourierGrowth/Definitions.lean), about 270 lines. They take fields, polynomials and ranks from Mathlib, and finite probability, Fourier coefficients, degree on the cube, restrictions, circuits, polynomial time and quantum circuits from the shared library. No complexes or stability conditions occur in them. [Examples](FourierGrowth/Examples.lean) states Theorem 1.1 in Mathlib's terms alone and for an XOR of ANDs, and tests the definitions on objects that meet them and on objects that fail.

| Paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.1 | `PolynomialGrowth` | `Polynomials` |
| A noisy polynomial is a random parity | `NoisyPolynomialIsRandomParity` | `Polynomials/Noise` |
| The bounds on ρ*, and the two forms of the conjecture | `RadiusBounds`, `ConjecturesEquivalent` | `Polynomials/Radius` |
| Theorem 1.2 | `CircuitGrowth` | `Circuits` |
| Theorem 5.1 | `MatrixGrowth` | `Mass/Conclusion` |
| Corollary 6.4 | `SmallBiasPlusNoise` | `Polynomials/Noise` |
| Section 6.2 | `GeneratorForPolynomials`, `GeneratorForCircuits`, `PolylogarithmicSeed`, `GeneratorFromGrowth` | `Generators` |
| The circuits cannot solve Forrelation | `ForrelationHardForCircuits` | `Forrelation` |
| It is easy for quantum computers | `ForrelationEasyForQuantum` | `Forrelation/Quantum` |
| Section 6.3, the ℓ-fold variant | `MultifoldHardForCircuits`, `MultifoldEasyForQuantum`, `ForrelationNeedsGrowth` | `Forrelation` |

## Reading the proof

Start with [Mass/Conclusion](FourierGrowth/Mass/Conclusion.lean). It derives Theorem 5.1 from three steps: `stability_conditions_exist`, `mass_bounds_norm` and `exists_light_object`.

| Paper | File | Main item |
|:-|:-|:-|
| Fact 3.1, most of which is in Mathlib | `Triangulated/Triangles`, `Triangulated/ExactFunctors`, `Modules/Splitting` | `IsExtension`, `derivedAdjunction`, `𝒟.induction_on_modules` |
| Lemmas 3.3, 3.4 | `Triangulated/TStructures`, `Triangulated/Images` | `IsTStructure`, `Cuts.exists_image` |
| Definition 3.5 to Lemma 3.8 | `Triangulated/Slicings`, `Triangulated/Stability` | `Slicing`, `Stability`, `Stability.mass` |
| Graded modules and their derived category | `Modules/Basic`, `Modules/Derived` | `GradedModule`, `𝒟` |
| Definition 4.1 | `Modules/Charge`, `Modules/Function` | `charge`, `r` |
| Lemma 4.2 | `Modules/Adjunction`, `Existence/Adjunction`, `Modules/Function` | `newVariable`, `NewVariable.subtract`, `r_Res`, `r_Ind` |
| Theorem 4.3 | `Existence` | `stability_conditions_exist` |
| Lemma 4.4 | `Modules/Bars`, `Modules/Barcodes`, `Existence/BaseCase` | `GradedModule.IsFinite.induction_on_bars`, `baseStability` |
| Lemma 4.5 | `Existence/Induced` | `NewVariable.induced` |
| Lemmas 4.7 to 4.9 | `Existence/Tilting`, `Existence/ExactCuts` | `RoughCuts.tilt`, `ExactCuts.stability` |
| Lemma 4.10 | `Existence/Step` | `NewVariable.RoughlyCompatible.compatible` |
| Lemma 5.2 | `Modules/Projections`, `Mass/Projections` | `image_of_projection` |
| Proposition 5.3 | `Mass/Norm`, `Mass/Roof` | `mass_bounds_norm` |
| Remark 5.4 | `Mass/Limit` | `exists_mass_lt_norm` |
| Fact 6.1, from the shared library | `Circuits` | `razborov_smolensky` |
| Lemma 6.2, Proposition 6.3 | `Circuits/Phases`, `Circuits/ProbabilisticPolynomials` | `complexNorm_phase_le_one`, `levelL1_le_of_probPolynomial` |

## Where the Lean differs

- **A graded module** is a functor from degrees and monomials to vector spaces. The objects are the complexes of such modules whose cohomology is bounded and finitely generated, where the paper takes bounded complexes of finitely generated modules. The usual equivalence between the two derived categories is not needed or proved. Every function with integer values is represented by an object (`exists_object`). The induction splits off the first variable, not the last.
- **The mass** is defined by the shortest path of semistable pieces. [Triangulated/ShortestPath](FourierGrowth/Triangulated/ShortestPath.lean) shows that the paper's path has this length. The uniqueness of its pieces (Lemma 3.6(b)) is not needed or proved.
- **The lemmas of Sections 3 and 4** are stated as the main proof uses them. For example, Lemma 3.8(a) lacks the strict inequalities, Lemma 4.2(a) has an extension for the direct sum, and Lemma 4.8(a) has cos 2ϑ instead of cos 3β.
- **The circuits** have free negations, which only enlarges the class.
- **The random walk** is quoted in Section 6.2 for the growth *ab*<sup>*k*</sup>. We prove the case *a* = 1, which gives both generators with the printed seed lengths.
- **Forrelation** has two strings and the usual thresholds 3/5 and 1/100. We derive the exponent 1/(8*h*) of Section 6.3 from Theorem 1.2, by the same proof as for the ℓ-fold variant. That proof of the theorem of Bansal and Sinha needs only level ℓ. The lower bounds are for large *n*.
- **Easy for quantum computers** means a constant number of queries, as in Section 6.3, and time polylog *n*. A single Turing machine writes the circuits for all lengths. Their gates come from a finite set, and a query counts as one gate.
- **Left out** are the illustrations of Section 2 and of the front page (the subcubes, the coil and the example over the reals), and the results that the paper only cites: the earlier bounds on Fourier growth, the sharper bounds at levels one and two, the exact radius at *d* = 2, the oracle of Raz and Tal, the short seeds for small bias, the generators from correlation bounds, and the exponent 1/(6*h*) − *o*(1) of note 000148 on Forrelation.

To check these proofs, run `python3 check.py polynomial-fourier-growth` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
