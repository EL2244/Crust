# The lower bounds for majority in Lean

This project proves the paper's three lower bounds from end to end, together with its other theorems. Nothing is assumed. The results that the proofs borrow, such as Markov's bound on negations and Tal's bound on the degree of a restricted formula, are proved too, here or in the libraries. The project uses Lean 4.34.1 and Mathlib.

## What to read

`Majority/Definitions/` and `Majority/Statements/` say what is proved, in under 400 lines. No other file of this project has to be trusted. Beyond Mathlib, they use these notions of the shared library:

- formulas, circuits and random restrictions, from `Formula`, `Circuit`, `DecisionTree` and `RandomRestriction` in `Shared/Complexity/Definitions/`;
- finite distributions, from `Shared/Probability/Definitions.lean`;
- `Cube.flipAt`, which flips a bit, from `Shared/Probability/Fourier/Definitions.lean`, and `cubePoint`, which reads bits as numbers, from `Shared/Algebra/MvPolynomial/Defs.lean`.

`Statements/Sanity.lean` tests the definitions. For example, the least sizes are attained, and parity needs n² ordinary leaves but one parity leaf. The second half of `Majority/Sanity.lean` tests the hypotheses, and its lemmas are stated next to their proofs. Majority jumps at the middle while parity jumps nowhere, so Corollary 8.3 applies to majority but not to parity. Theorem 3.1 fails unless log M = Ω(1/ε).

The models also hold the textbook constructions. Majority, parity and inverters have circuits of linear size and logarithmic depth, as Theorem 17.3 supposes (`Circuits/Counting`). Majority has formulas of polynomial size, and Batcher's sorting network computes it with n ⌈log n⌉² monotone gates (`Circuits/Sorting`). Without a bound on the size, ⌈log (n + 1)⌉ NOT gates suffice for every function, as Markov showed (`Circuits/Markov`).

| Paper | Statement | Proof |
|:-|:-|:-|
| **Theorem 1.1**: monotone formulas | `MonotoneFormulaBound` | `SensitivityMoment` |
| Introduction: secret shares | `AverageShareBound`, `QuotedSizeIsImpossible` | `SensitivityMoment` |
| Theorem 2.1 and Section 2: the score | `SensitivityBound`, `ScoreIsSubadditive`, `TwoVariablesLimitTheExponent` | `SensitivityMoment` |
| Corollary 6.4: depth, other thresholds | `MonotoneDepthBound`, `MonotoneThresholdBound` | `SensitivityMoment` |
| Theorem 7.1: shrinkage exponent 5/2 | `MonotoneShrinkage` | `MonotoneShrinkage` |
| **Theorem 1.2**: formulas with negations | `FormulaBound` | `SymmetricFunctions` |
| Theorem 3.1: shrinkage with parity leaves | `ParityShrinkage` | `ParityShrinkage` |
| Theorem 3.2: polynomials of small weight | `LowWeightApproximation` | `Approximation` |
| Corollary 8.3: majority stays quadratic | `QuadraticWithParityLeaves` | `ParityLeaves` |
| Theorem 3.3 and its consequences | `JumpBound`, `CountingBound`, `MostSymmetricFunctions` | `SymmetricFunctions` |
| Remarks 14.1 and 14.2: limits of the method | `SecondBitIsEasy`, `SomeFunctionResists` | `Limits/` |
| **Theorem 1.3**: monotone circuits | `MonotoneCircuitBound` | `Circuits` |
| Theorems 17.1 and 17.2: explicit bounds | `ThresholdCircuitBound`, `AlternationBound` | `Circuits` |
| Theorem 17.3: negations in linear size | `LinearSizeNegations`, `LogDepthNegations` | `FewNegations` |

The theorem that proves `FormulaBound` is `formula_bound`, and so on. Each file in the last column opens with an account of its argument, whose steps are in the folder of the same name. `FewNegations` shares the folder of `Circuits`, and the two remarks are in `Limits/SecondBit` and `Limits/Resisting`.

## Following the proofs

The paper's lemmas appear in the comments under their printed numbers, so a search for "Lemma 10.9" finds the counterpart of that lemma. These are the best places to start.

- *Monotone formulas.* In `SensitivityMoment/Subadditivity.lean`, `weightedScore_and_le` settles the accounts of the mixed faces.
- *Formulas with negations.* `SymmetricFunctions.lean` compares the two estimates of the restricted size. The upper one is put together in `ParityShrinkage.lean`. It rests on `Slack.lean`, which shows that a gate with little slack rarely leaves the class of simple functions, and on `SmallFormulas.lean` and `DecisionLists/` (Sections 10 to 12).
- *Circuits.* `exists_constant_subcube`, in `Circuits/Subcubes.lean`, takes quiet variables across the threshold.

## Differences from the paper

The statements have the paper's constants. Four are slightly stronger: Theorem 3.2 does not ask for a read-once formula, Corollary 8.3 allows a jump at any layer, the constant for counting modulo q does not depend on q, and the function of Remark 14.2 exists for any range of rates and any additive term.

The intermediate lemmas often have altered constants, and keep only the parts that are used. The comments at the top of the files describe where the argument changes course. The larger changes follow.

- Lemma 8.2 filters out the slow waves in a finite cyclic group, and needs no integrals.
- Section 9 builds its network by induction on the formula. An inequality that is maintained one edge at a time replaces Lemma 9.1.
- Section 7 replaces the decomposition tree by two inductions. Sections 11 and 13 cut formulas with a single lemma, `le_of_segments`.
- Sections 12 and 13 keep their bounds linear, so that they add up along the formula. Lemma 12.3 averages over thresholds, and Lemma 13.7 is applied to a whole subformula at once, which saves the paper's step about the influence terms.
- Part III counts the changes of the NOT gates by a monotone function. It reaches Theorem 17.3 by the rounds of Lemmas 17.5 and 17.6, without stating their explicit inequalities.

The constructions that the paper cites for comparison, such as Valiant's and Sergeev's formulas and the sorting network of size O(n log n), are not formalized. Nor is the Benaloh–Leichter scheme: `AverageShareBound` counts the leaves, of which each gives out one value. `SecondBitIsEasy` states the jumps and the size from Remark 14.1, but not the depth or the size with XOR gates. As for Remark 14.2, the bound for the inner product is the lemma `card_le_sqrt_Lxor`, an OR with switches stands in for the paper's AND as the resisting function, and the closing comment on the exponent c has no counterpart. `TwoVariablesLimitTheExponent` states the exponents that fail in the two-variable examples.

To check these proofs, run `python3 check.py majority-superquadratic-formulas` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
