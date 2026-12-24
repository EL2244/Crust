import ConcreteGap.Definitions
import Shared.Algebra.Graphs.MultigraphDefs
import Shared.Complexity.Definitions.PolyTime

/-!
# What is proved

The two theorems of the paper's introduction, its theorem on bisections, and a check on the definitions. None has a
hypothesis.
-/

namespace ConcreteGap
open Complexity

/-- **Key agreement at a concrete size.** A polynomial-time algorithm, given `n` in unary, prints a protocol with keys of
128 bits. These protocols have gap 1.07 from the size `2⁴³` on, 1.156 from `2⁵⁰` on, and 1.25 from `2⁸⁷` on.

An algorithm may hold any finite table, so at any one size this says that a protocol exists. The proof shows more. It gives
formulas for the messages and the key, and all circuits of size at most `n` that compute them and show nothing else have
these gaps: see `IsImplementation.hasGaps`. -/
def KeyAgreementWithGap : Prop :=
  ∃ P : ℕ → Protocol 128, PolyTime P ∧ HasGap P 1.07 (2 ^ 43) ∧ HasGap P 1.156 (2 ^ 50) ∧ HasGap P 1.25 (2 ^ 87)

/-- **A function in P that needs five gates for each input bit.** It is hard on average for `5 N` gates at every length
`N ≥ 2⁶⁵`, and for `4.7 N` gates at every length `N ≥ 2⁴⁴`. -/
def CircuitLowerBound : Prop :=
  PolyTime hardFunction ∧ HardOnAverage hardFunction 5 (2 ^ 65) ∧ HardOnAverage hardFunction 4.7 (2 ^ 44)

/-- **Bisections with explicit error terms.** The `N` vertices of a cubic multigraph can be divided into two equal halves with
few edges between them. -/
def ExplicitBisections : Prop :=
  ∀ (N M : ℕ) (G : Multigraph (Fin N) (Fin M)), G.IsRegularOfDegree 3 → ∃ W : Finset (Fin N), 2 * W.card = N ∧
    (G.cut W).card ≤ min (0.13 * N + 2500 * √N) (min (0.1242 * N + 3.8e6 * √N) (0.123 * N + 5.1e8 * √N))

/-- A check on the model: the parties cannot communicate behind the eavesdropper's back. If their keys always agree, then
some circuit computes the key from the transcript. So the security above comes from a lower bound on circuits. -/
def LargeCircuitsLearnTheKey : Prop :=
  ∀ k (P : Protocol k), P.KeysAgree → ∃ eve S, HasCirc eve S ∧ ∀ r, eve (P.transcript r) = P.key alice r

end ConcreteGap
