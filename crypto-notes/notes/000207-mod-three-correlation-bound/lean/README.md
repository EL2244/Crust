# How well can a polynomial modulo 2 count modulo 3? The proofs in Lean

These files prove every numbered result of the paper, with the paper's constants, and the consequences drawn in its abstract, introduction and front page. They use Lean 4.34.1, Mathlib and our shared library. Nothing is assumed. Wilson's rank formula is quoted in the paper and proved here, and Razborov's approximation is built from the shared library's proofs.

## What to read

[Definitions.lean](ModThree/Definitions.lean) and [Statements.lean](ModThree/Statements.lean), about 280 lines in all, state the paper's results, and [Main.lean](ModThree/Main.lean) pairs each with its proof. Besides Mathlib, they rest on two things from the shared library: the degree of a function (Algebra/MvPolynomial/Defs) and, for Section 4 only, circuits (Complexity/Definitions/Circuit and CircuitClasses). Lemma 2.1, Theorem 2.2 and Lemma 3.2 are only steps, and are stated where they are proved.

For the paper's idea, read `card_blue_le_mistakes` in [Digit/OneDigit](ModThree/Digit/OneDigit.lean) and its three steps: the number of mistakes is a rank (`rank_leftMulMatrix`, in Rank/Multiplication), that rank is at least the sum over the staircase (`Raises.sum_rank_leadingBlock_le`, in Rank/LeadingPart), and the sum counts the blue inputs (`sum_rank_eq_card_blue`, in Digit/Stripes).

| In the paper | In Lean | Proved in |
|-|-|-|
| Theorem 1.1 | `CountingModThree` | Frequencies/Three |
| Counting is optimal up to π/2 | `CountingIsNearlyOptimal` | Frequencies/Three |
| The best correlation climbs in steps; exp(−Θ(n/d²)); 2⁻⁷⁷³ | `BestCorrelationClimbsInSteps`, `BestCorrelationJumps`, `OrderOfBestCorrelation`, `MillionBits` | Frequencies/Three |
| Nearly useless well below degree √n, nearly perfect well above | `NearlyUselessAtLowDegree`, `EquallyOftenOnEachRemainder`, `NearlyPerfectAtHighDegree` | Frequencies/Three |
| Lemma 2.1 | `Raises.rank_leadingPart_le` | Rank/LeadingPart |
| Theorem 2.2 | `wilson` | Rank/Wilson |
| The digits of the weight; Theorem 2.3 | `CountingInBinary`, `OneDigit`, `CountingErrsOnBlue` | Digit/OneDigit |
| Theorem 3.1; the conjecture on symmetric polynomials, up to π/2 | `EveryFrequency`, `SymmetricIsNearlyOptimal` | Frequencies/EveryFrequency |
| Testing for one remainder | `OneRemainder`, `OneRemainderAtDegreeOne` | Frequencies/OneRemainder |
| Lemma 3.2 | `degree_digit`, `degree_digit_sub_sigma` | Digit/Degree |
| Corollary 4.1, and its form for AC⁰[2] | `CircuitsWithXor`, `ConstantDepth` | Circuits |
| Theorem 5.1 | `SumsOnBlocks` | Blocks/Sums |
| An XOR of majorities | `XorOfMajorities` | Blocks/Majority |
| Theorem 5.2, Proposition 5.3 | `CorrelationModuloPrime`, `AdvantageForParity` | Blocks/OddPrimes |
| Theorem 6.1 | `EquallingParity` | Parity/AnyField |
| Theorem 6.2 | `NoRealAdvantage` | Parity/Reals |

[Sanity.lean](ModThree/Sanity.lean) recovers the numbers of Figures 1 and 2 from the definitions: 1 + 6 + 14 + 6 + 1 = 28, and 49.98%. It also tests the definitions: a constant has correlation 2⁻ⁿ and the test whether 3 divides the weight has a large one, one XOR gate computes parity, counting modulo 3 is not in AC⁰[2], and Theorems 6.1 and 6.2 fail without their hypotheses. The correlation is small exactly when the output is 1 about equally often on the three remainders (`imbalance_le_correlation`, `correlation_le_imbalance`). The quantity r(f) is zero if f already has degree D (`gain_eq_zero`), and close to 1/2 for majority and parity on large blocks (`le_gain_majority`, `le_gain_parity`). `weight_eq_card`, `e_eq_exp` and `mismatch_eq` spell out three notions taken from Mathlib.

## Where Lean and paper differ

**Statements.** Theorems 1.1 and 3.1 give a polynomial that counts modulo D, a stronger property than being symmetric. Theorem 2.2 is proved over any field, and Theorem 2.3 also for D = 1. For the test of one remainder, the upper bound is stated from D = 4 on, and for D = 2 it is Theorem 1.1 with `testCorrelation_le`. At degree one the statement says that a good polynomial exists, and the proof takes the XOR of all the bits but one. When the paper writes O, Θ, "about" or "nearly", the Lean proofs fix explicit constants of their own.

**Proofs.** The route is the paper's, apart from small points and these:
- *Theorem 3.1.* The square wave of Step 4 also does the work of Step 1.
- *Lemma 3.2.* Vandermonde's identity takes the place of the generating function.
- *Corollary 4.1.* The approximation is corrected by a majority vote rather than by the power series. The constant is the same.
- *Theorem 5.1.* The random walk is run on the ranks of the powers of the leading part, so no Jordan form is needed.
- *Lemma 2.1 and Theorem 6.1.* Frobenius's rank inequality takes the place of chosen submatrices and subspaces, and degrees or blocks are added one at a time.

**Not formalized** are the comparisons with earlier work, among them the other route in Section 3, the remarks of Section 7 and four remarks in Sections 5 and 6: that r(f) is small when D is far above √B, that Proposition 5.3 makes n/d² the best order of the exponent, that the bound of Theorem 5.2 must fade as p grows, and that Theorem 6.2 fails from degree about 0.68√n.

To check these proofs, run `python3 check.py mod-three-correlation-bound` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
