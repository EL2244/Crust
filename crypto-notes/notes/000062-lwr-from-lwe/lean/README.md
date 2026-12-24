# Rounding costs one unknown: the Lean proofs

This project proves all the theorems, propositions and lemmas of the paper with their printed bounds, every numerical case, and the probability that Alice recovers the key. Each reduction is a program whose steps are counted. Nothing is assumed: there is no hypothesis from the literature, and the only axioms are Lean's three standard ones. The project uses Lean 4.34.1, Mathlib and our shared library.

## What to read

These three files, about 400 lines in all, say what is proved.

- [Definitions/Problems.lean](OneUnknown/Definitions/Problems.lean): LWE, LWR, the errors and the key exchange.
- [Definitions/Reductions.lean](OneUnknown/Definitions/Reductions.lean): straight-line oracle programs, and Definition 3.3.
- [Statements.lean](OneUnknown/Statements.lean): the results, in the paper's order.

These files take residues, matrices, units and prime powers from Mathlib. From the shared library they take distributions of finite support (`Law`, which `Law.equivPMF` identifies with Mathlib's finitely supported `PMF`s), LWE samples, discrete Gaussians and Boolean circuits. For the idea of the proof, read [Rounding/Repair.lean](OneUnknown/Rounding/Repair.lean) and then [Rounding.lean](OneUnknown/Rounding.lean). [OneUnknown.lean](OneUnknown.lean) explains their notation.

| Paper | Lean | Proved in |
|-|-|-|
| Theorem 3.4 | `Rounding` | `Rounding` |
| Proposition 4.1 | `Converse` | `Dither` |
| Theorem 5.1 | `NoiseThenRounding` | `Rounding` |
| Theorem 5.2 | `ShortSecretRounding` | `ShortSecrets` |
| Theorem 5.3 | `RoundedBothSides` | `KeyExchange` |
| Proposition 6.1 | `FewMoreUnknowns` | `FewMoreUnknowns` |
| Theorem 6.2 | `SameDimensionRounding` | `SameDimension` |
| the same from uncut Gaussian errors | `SameDimensionRounding.FromGaussian` | `Gaussian` |
| Section 7.3 | `AliceRecoversKey` | `KeyExchange/Agreement` |
| the five numerical cases | the result's name, with `.Numerical` | `NumericalCases` |
| Lemma 7.1 | `normal_form`, `normal_form_search` | `ShortSecrets/NormalForm` |
| Lemma 8.1 | `error_free_samples` | `FewMoreUnknowns/ErrorFree` |
| Lemma 8.2 | `twoQuestions_random`, `_real`, `_exact` | `SameDimension/Square` |
| Lemma 8.3 | `guessAndAsk_random`, `_real` | `SameDimension/Guessing` |

The four lemmas are stated beside their proofs, with the samples already divided into two blocks. Lemmas 8.2 and 8.3 give only the probabilities: their two calls and their steps are counted in Theorem 6.2.

## The model of a reduction

One step is an arithmetic operation, a rounding or a random draw, on bits or on residues modulo at most `q` (or `p`, if that is larger). As the paper allows, a program has exact samplers and constants that depend on the parameters. It is non-uniform, like a circuit, so what a reduction transfers is hardness against non-uniform attackers.

`ReductionsPreserveHardness` tests the model: every reduction carries hardness against the shared library's Boolean circuits, at a cost of `100 (⌈log₂ q⌉ + 2)³` gates per step, which is below `2²¹` in all the numerical cases. `Rounding.ForCircuits` is the resulting form of the decision half of the main theorem, and `RoundedBothSides.ForCircuits` that of the numerical key exchange, where the reduction costs at most `2⁵⁹` gates. [Tests/Sanity.lean](OneUnknown/Tests/Sanity.lean) shows that a reduction can fail to exist: the bounds of Theorems 3.4 and 6.2 fail in small cases with wider errors than they allow, and two bits cannot be compared in zero steps. It also checks that a circuit sees all of its data.

`RoundingErrorLaw` and `StandardErrors` check that `ξ` is the law of a rounding error, and that binomial errors and Gaussians with their tails cut meet the hypotheses of Section 6. `ErrorsAreOftenUnits` checks that the term `ν_φⁿ` of Theorems 5.2 and 5.3 is at most `2⁻ⁿ` for every `k ≥ 2`, and `ν_eq_totient` gives `ν` in terms of Euler's totient.

## Where the Lean differs from the paper

- It does without a few side conditions: `n ≥ 1` in Theorems 5.2 and 5.3, `q ≥ 2` in Theorem 6.2, and the prime power in Lemma 7.1, where `ν` takes the place of `1/ρ`.
- The numerical case of Theorem 5.3 also covers the masked key that Bob sends. In the numerical case of Theorem 6.2, "about 25√ε" is `25 √ε + 2⁻⁵⁰⁰`.
- Section 6 uses "Gaussian errors" to mean a Gaussian with its tails cut. The Lean files also prove both parts of Theorem 6.2 for the usual discrete Gaussian, with a bound on the tails added to `ε`. In that version part (a) sets `θ = 2η + 1`, a simple choice but not the best.
- In Proposition 6.1 the reduction never gives up. It exchanges the marked samples with a queue of error-free ones, so a random instance stays exactly uniform.
- Lemma 8.3 is proved by a change of variables, with no greatest common divisor.
- Lemmas 7.1, 8.1 and 8.3 share an analysis of Gaussian elimination.

The remarks on other authors' work are not formalized.

To check these proofs, run `python3 check.py lwr-from-lwe` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
