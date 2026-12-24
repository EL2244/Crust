# Shorten any balanced code and it becomes random, in Lean

The theorem of the paper, its version for larger fields and the equivalence with LPN are proved here with the paper's
constants, including the bound log n ≥ 2.5·10⁷. So are the examples and counterexamples of the introduction, apart from
those in the paragraph on related work. Nothing is assumed: there is no hypothesis from the literature, and no axiom
beyond Lean's standard three. The code is for Lean 4.34.1 and Mathlib.

To trust it, read [Definitions.lean](RandomShortening/Definitions.lean) and [Statements.lean](RandomShortening/Statements.lean),
under 300 lines together. Beyond Mathlib they use the shared library's finite distributions, linear codes, Boolean
circuits, LPN and quasi-polynomial growth. [Main.lean](RandomShortening/Main.lean) pairs each statement with its proof.

| In the paper | Statement |
|-|-|
| Theorem 1.1; without the term 2⁻ᵏ, if one draws until dimension k is left (end of Section 11) | `BalancedCodesBecomeRandom`; `DownToAnyDimension` |
| Theorem 1.1 from log k₀ ≥ ℓ¹⁴ (Section 4.1) | `SmallerDimensionSuffices` |
| Theorem 4.1; for a code | `AnyField`; `CodesOverAnyField` |
| Corollary 4.2 | `RandomKeptRows` |
| The reduced equations are LPN at the same noise rate (Section 1, from Lemma 3.2) | `RandomnessWithoutNoise` |
| Proposition 3.1(a), (b), and the paragraph after it | `HintsFromLPN`, `LPNFromHints`, `QuasiPolynomialEquivalence`, `LowNoiseIsEasy` |
| Random codes and duals of BCH codes are balanced | `MostCodesAreBalanced`, `DualBCHIsBalanced` |
| Two ones in a row; Reed–Solomon codes | `TwoOnesForever`, `TwoOnesNeverRandom`; `ReedSolomonForever`, `ReedSolomonNeverRandom` |
| The starting dimension must be nearly quadratic | `CountingBound`, `NearlyQuadraticIsNeeded` |
| The term q⁻ᵏ⁻¹ is needed (end of Section 11) | `LastTermIsNeeded` |
| Lemma 2.1 | `CrowdedMaps` |

The hypotheses of Theorem 1.1 can be met (`exists_balanced_independent`), and so can those of the statement about BCH codes,
at a length below 64k₀⁶ (`exists_short_dualBCH`). [Sanity.lean](RandomShortening/Sanity.lean) tests the other definitions
on objects that meet them and on broken ones that fail.

## The proof

The Lean takes the same main steps as Sections 4 to 11 and uses the parameters of Section 4.1.

Fix a test, and call a code *structured* if the test tells its next row from a uniform vector.
[NextRow.lean](RandomShortening/NextRow.lean) puts three steps together: structure persists under shortening, structure
keeps the observer's list short, and the list is bound to grow.

| Step | Lean | Closest in the paper |
|-|-|-|
| What the small bias gives | `SmallBias.flat`, `SmallBias.pr_long_sum_le` (Bias/) | Lemmas 5.2–5.4 |
| Structure persists | `structured_persistent` | Proposition 4.4 |
| Structure keeps the list short | `structured_listed` (Hashing/) | Proposition 4.5; Sections 6 and 7 |
| The kernel remembers its rows | `kernel_remembers` (Kernel/) | Lemma 8.3 |
| There are many maps, with differences of large rank | `State.exists_link` (Round/) | Lemma 10.8 |
| Differences of differences | `Tower.not_crowded` (Tower/) | Proposition 9.8 |
| The list is bound to grow | `State.round`, `list_grows` (Growth.lean) | Lemma 10.1, Proposition 4.6 |
| The next row looks uniform | `next_row_looks_uniform` | Proposition 4.3 |
| From the next row to the whole minor | `Suitable.minor`, `Admissible.minorIsRandom`, `Admissible.freshMinorIsRandom` (Fixed/) | Section 11 |

Propositions 4.3, 4.4, 4.6 and 9.8 and Lemmas 8.3, 10.1 and 11.1 keep the constants of the paper. For Lemma 10.1 the Lean proof also requires σ + D¹³ ≤ D¹⁵; this condition holds everywhere the lemma is used. `structured_listed` is Lemma 7.1 with κ substituted for ⌈log K⌉, and this version implies Proposition 4.5. A code need not be invariant under scalars (`SmallBias`), and flatness refers only to subspaces, not to their cosets (`Flat`). The smaller lemmas are **not all proved as printed**. Many have other
constants, and the Lean gets by with weaker forms of Lemmas 5.2, 5.4 and 5.6(ii). It also argues differently in a few
places: it shows by characters that rows span (Lemma 5.2), chooses probes greedily (Lemma 5.6), bounds a small power of
the likelihood in place of Azuma's inequality (Lemma 8.5), compares with independent copies (Lemma 9.4(i)), takes a nearly
cheapest descent (Lemma 9.6), has types for each depth (Section 10.1), draws down to dimension k one step at a time
(end of Section 11), and wires the random choices into the circuit of Proposition 3.1(a).

## Where the statements differ from the paper's

- `DownToAnyDimension` is stated for balanced binary codes, with the distance 1/n² in place of 3/n². The theorem behind it,
  `Admissible.freshMinorIsRandom`, holds over any field.
- Solvers are circuits, as in the paper, and the statements say that a circuit exists, not how to find it. The noise rate
  may be any real number. A probabilistic circuit has uniform random bits where one is constructed, and bits from any
  distribution in Proposition 3.1(b). A revealed position is written as a unit vector.
- Lemma 3.2 is proved with other constants and, as it is used, with no position forbidden
  (`Balanced.pr_dependent_rows_le`, `LPN.close_reduction`).
- The paper cites a textbook for the duals of BCH codes. The Lean code proves the bound behind this, due to Carlitz and Uchiyama, with a constant that is worse but still enough.

To check these proofs, run `python3 check.py shortened-codes-become-random` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
