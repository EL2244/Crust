# Patarin's mirror theorem in Lean

This proves the mirror theorem in every finite group, the counterexamples that fix its range, its variants, and the two security
bounds of the paper, all with the printed constants. It uses Lean 4.34.1 and Mathlib. Nothing is assumed: there is no hypothesis
from the literature, and only Lean's three standard axioms are used.

## What to read

[Definitions](MirrorTheory/Definitions.lean) and [Statements](MirrorTheory/Statements.lean), about 340 lines together. Mathlib provides groups, their actions and connected components. The other notions come from three short files of the shared library: finite
probability (`Shared.Probability.Definitions`), multigraphs (`Shared.Algebra.Graphs.MultigraphDefs`) and algorithms with an oracle
(`Shared.Cryptography.Definitions.Queries`). The main theorem is

```lean
def MirrorTheorem : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p e : ℕ) (S : System G (Fin p) (Fin e)), S.IsAcyclic → S.NonDegenerate →
    8 * ∑ A ∈ S.nontrivialComponents, #A ^ 3 ≤ card G → S.MirrorInequality
```

[Sanity](MirrorTheory/Sanity.lean) shows that the hypotheses can be met, and that `(N)ₚ / Nᵉ` is the average over the constants. It
shows that a permutation by itself fails the test of Theorem 6.2 for `N > 644`, and it has the paper's two small examples on the limits of
Corollaries 3.2 and 6.1. The hypotheses of Theorem 3.1 are met with several orbits and with forbidden values at the end of
[Systems/Throws](MirrorTheory/Systems/Throws.lean).

## The paper's results

| Paper | Statement | Proved in |
|-|-|-|
| Front page: gluing can only help | `GluingHelps` | Systems/GluingHelps |
| Theorem 1.2, and its usual forms | `MirrorTheorem`, `UsualForm` | Systems/MirrorTheorem |
| Theorem 1.3, Remark 5.4 | `Range`, `ApproximateRange` | Lines/Range |
| The function π(0‖x) ⊕ π(1‖x) | `XorOutputsAreLikely`, `XorIsPseudorandom`, `WaitingForZeroIsBest` | Constructions/XorOfPermutation |
| Theorem 3.1 | `RandomSetsTheorem` | RandomSets/Disjoint |
| Corollary 3.2 | `ForbiddenValues` | Systems/MirrorTheorem |
| Proposition 5.1, and its use in Section 5.2 | `BirthdayRange`, `BirthdayRangeWithCycles` | Systems/UnionBound |
| Example 5.2, Theorem 5.3, Remark 5.5 | `ExplicitCounterexample`, `Counterexamples`, `NoLinearCondition` | Lines/Counterexamples |
| Front page: the cubes are necessary | `CubesAreTight`, `CubesAreNecessary` | Lines/Counterexamples |
| Corollaries 5.6 and 6.1 | `SmallIntersections`, `SeveralPermutations` | Systems/Variants |
| Theorem 6.2 | `EncryptedDaviesMeyerIsPseudorandom` | Constructions/EncryptedDaviesMeyer |
| Theorem 6.3 | `RandomSetsAvoidingEvents` | RandomSets/AvoidingEvents |
| Corollary 6.4 | `NonEquations` | Systems/NonEquations |

The heart of the proof is the folder `Greedy`, which is Section 4. `Process` places the sets greedily, `OnePoint` follows the effect
of one point (Lemma 4.2), `Concentration` is Lemma 4.3, `Forecasts` is Lemma 4.4, and `Trace` has its formula (4.4) and Lemma 4.5.
`Balance` adds them up to inequality (4.2).

## Where Lean and paper differ

Some statements are slightly more general. The lower bounds hold without `p ≤ N`, and Corollary 3.2 holds without `e ≥ 1`. In Section 3, `N` can be any lower bound on the orbit sizes, and `w₀` any number at least as large as `w₁`. Remark 5.4 has the
factor `81` in its `Θ`. The counterexamples for the cubes and for Remark 5.5 have less than one percent of the average number of
solutions.

Two conventions lose nothing. Distinguishers are deterministic, since only their queries are counted. The random variables of
Theorem 6.3 take their values in one type, which may be the disjoint union of their ranges.

The proofs follow the paper, and the comment at the top of each file says where that file departs from it. The main departures are as follows.

- Section 4 is proved without the symmetry, which enters afterwards to compute the first forecasts (`greedy_b`).
- The influence of one point is a finite product of matrices, in place of a geometric series.
- The drift of the product of the forecasts is found by cases, according to whether the new set meets `S`, in place of the
  telescoping sum (4.5).
- Lemma 4.3 has `0.77` for `0.39`. Theorem 3.1 has room for this.
- The identity `Z = E ∏ aᵢ` and Jensen's inequality are applied together, one step at a time.
- The union bound that Remark 5.4 cites is proved (`System.union_bound`).

Not formalized are the rough count of Section 2 and Remark 6.5 on other kinds of equations.

To check these proofs, run `python3 check.py short-proof-mirror-theorem` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
