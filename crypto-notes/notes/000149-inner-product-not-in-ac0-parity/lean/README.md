# The lower bounds for inner product, in Lean

Every numbered result of the paper is proved here, with the paper's constants. **Nothing is assumed.** The standard tools (probabilistic polynomials, the switching lemma, Dickson's theorem, Hoeffding's inequality) are proved too, here or in the shared library. The only axioms are Lean's usual three.

To see what is proved, read [Definitions.lean](AC0OfParities/Definitions.lean) and [Statements.lean](AC0OfParities/Statements.lean), about 310 lines in all. Besides Mathlib, they take from the shared library circuits (`Complexity.Definitions.Circuit` and `CircuitClasses`), probability and Fourier coefficients (`Probability.Definitions`, `Probability.Fourier.Definitions`) and the degree of a function (`Algebra.MvPolynomial.Defs`). Each statement is proved by the theorem of the same name in snake case.

The project uses Lean 4.34.1 and Mathlib. [project.json](project.json) lists what the checker replays.

| In the paper | Statement | Proved in |
|:-|:-|:-|
| Theorem 1.2(a) | `SizeLowerBound`; `InnerProductNotInAC0Parity`, `ProperSubclass` | SizeBounds; Classes |
| Theorem 1.2(b), (c), and the majority vote | `ExponentialSizeAdvantage`, `PolynomialSizeAdvantage`, `NoMajorityVote` | SmallAdvantage |
| Lemma 2.2, and the granularity of its polynomial | `CircuitsHavePolynomials`; `PolynomialsAreGranular` | Approximation; Granularity |
| Lemmas 2.3 and 3.1 | `GranularAgreement`, `GranularXorLemma` | ExplicitBounds |
| The ranges of degrees in Section 4 | `LogarithmicDegree`, `SquareRootDegree` | SmallAdvantage |
| Section 5: preprocessing both vectors, Proposition 5.1 | `TwoSidedBarrier`, `GranularityIsTight` | Limits |
| Section 5: the exponent 1/(4*h* − 4) | `SharperSizeLowerBound` | SizeBounds |
| Theorems 6.1, 7.1(i) and 7.1(ii) | `HardForParities`, `HardForPolynomials`, `HardForSplitPolynomials` | ExplicitBounds |
| Lemma 7.2 | `WeightedMask`, `WeightedMatching` | Weights |
| Rothblum's assumption for linear maps, Corollary 8.1 | `LinearPreprocessing`, `OneSidedPreprocessing` | Corollaries/Preprocessing |
| The same for λ outputs at a time | `LinearPreprocessingManyOutputs`, `OneSidedPreprocessingManyOutputs` | Corollaries/Preprocessing |
| Corollary 8.2, and the conjecture for quadratics | `QuadraticsAreHard`, `LargeFourierCoefficient`, `FourierConjectureForQuadratics` | Corollaries/Quadratics |
| Corollary 8.3, and the circuit with two layers | `OneLayerIsWeaker`, `TwoLayersSuffice` | Corollaries/Layers |
| Remarks: few parities suffice; agreement in sign; the factor 2<sup>*D*</sup>; multiplication in a field of 2<sup>*m*</sup> elements | `HasCircuit.exists_few_parities`; `granular_zero_scaled`; `advantage_zero_GIP`; `field_multiplication_is_hard` | Classes; Limits; Examples; Corollaries/Quadratics |

## Where the statements differ from the paper

- NOT gates are free, so the size counts only AND and OR gates. This strengthens the lower bounds: `inSizeDepth_of_not_gates` turns a circuit of Definition 1.1 into one of ours.
- Granular functions have real values, and granularity forces those values to be rational. The functions of Lemma 7.2 also have real values.
- In inequality (7.2) the threshold is max(0, 2κ + 1 − *D*), so the condition κ ≥ *D* is not needed. Parts may be empty.
- The depth of an AC⁰[2] circuit counts its parity gates too, as usual, and depth and paths are taken over all gates, even those that do not reach the output. For constant depth this changes nothing in Corollaries 8.1 and 8.3.
- Rothblum lets the maps *g* and *g*′ share random coins. The statements fix the maps, so the bounds hold for every value of the coins, and hence on average (`Close.bind` in the shared library).
- Lower bounds hold for all large *m*, and the exponent 1/3 − *o*(1) is read as every β < 1/3. Several statements also allow *h* = 0.
- Results that the paper only quotes for comparison are left out, such as the upper bound 2<sup>*O*(*m*<sup>1/(*h*−1)</sup>)</sup>. So are the numerical illustrations, the remark that Σ *x*<sub>*i*</sub>*y*<sub>*i*</sub> is 2-granular, the aside on Ax's theorem, and the closing remark that the gap in Corollary 8.3 is quasi-polynomial.

[Examples.lean](AC0OfParities/Examples.lean) tests the definitions: for instance, every function has a circuit of exponential size, inner product of length *a*<sup>*j*</sup> has one of size 2<sup>*O*(*a*)</sup> in depth 2*j* + 1 (`hasCircuit_IP_pow`), a function that the circuits may read is not `Hard`, and the barrier of Section 5 fails for parities. There are further tests beside the proofs. The class properly contains AC⁰ (`AC0_ssubset_AC0Parity`), the sign of inner product has granularity exactly *m* (`granular_sign_IP_iff`), and inner product has rank 2*m* (`rank_IP`). The random walk of Lemma 7.2 has the law that the paper describes (`pr_step_ne_zero`, `pr_walk_neg`, `walk_pair`), and on one block the paper's basis spans its ring (`Block.span_u_eq_weightedSpan`).

## Reading the proof

Start with [Mask.lean](AC0OfParities/Mask.lean), the short argument of Section 2, and [Blocks.lean](AC0OfParities/Blocks.lean), which builds its basis. Both depend on the version of Nakayama's lemma given in [Coefficients.lean](AC0OfParities/Coefficients.lean). Section 3 is [Switch](AC0OfParities/Matching/Switch.lean), [OnePart](AC0OfParities/Matching/OnePart.lean) and [TwoParts](AC0OfParities/Matching/TwoParts.lean). [Weights.lean](AC0OfParities/Weights.lean) concludes that the hard function is far from polynomials, and [Hardness.lean](AC0OfParities/Hardness.lean) that it is far from circuits, by [Approximation.lean](AC0OfParities/Approximation.lean). In a few places the proof argues differently from the paper.

- The proof of Lemma 2.3 follows the form of Section 2.4: it builds no mask, and it bounds the number of errors as a rank.
- The counting arguments of Sections 2 and 3 are given once, over ℤ[2<sup>1/*D*</sup>] as in Section 7. Lemmas 2.3 and 3.1 and Theorem 6.1 all follow from the case *D* = 1.
- Nakayama's lemma takes the place of ranks modulo 2, so the lattice *M* needs no basis.
- The parts are joined two at a time, with an explicit homotopy in place of Jordan blocks.
- In Lemma 2.2 the number of factors at the top gate is left open, and a bottom gate is charged only for its parities. This gives the exponent 1/(4*h* − 4), from which Theorem 1.2(a) is deduced, and saves a level in Theorem 6.1(c) too (`sharper_advantage_bound`).

To check these proofs, run `python3 check.py inner-product-not-in-ac0-parity` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
