import DecodingHard.Definitions
import Shared.Probability.Entropy.Definitions

/-! # What is proved -/

namespace DecodingHard

open Complexity PromiseProblem

/-! ## Decoding within half the minimum distance is NP-hard -/

/-- **Theorem 1.2.** For every constant `α > 0`, bounded-distance decoding is NP-hard under randomized reductions. If it has a
bounded-error probabilistic polynomial-time algorithm, then NP = RP. If it has circuits of polynomial size, then
NP ⊆ P/poly. -/
def BoundedDistanceDecodingIsHard : Prop := ∀ α : ℝ, 0 < α →
  NPHardUnderRandomizedReductions (BDD α) ∧ ((BDD α).InBPP → NP = RP) ∧ (HasSmallCircuits (BDD α) → NP ⊆ PPoly)

/-- **The conjecture of Barg and Vardy**, for randomized reductions. For a code given by a generator matrix the promise is
`d(C) ≥ 2w + 1`. The second part is the same for a code given by a parity-check matrix. -/
def BargVardy : Prop :=
  NPHardUnderRandomizedReductions (DecodingWithDistance fun w => 2 * w + 1) ∧ NPHardUnderRandomizedReductions SyndromeDecoding

/-- **Finding the codeword is as hard.** If `α d(C)` errors can be corrected efficiently in every code, then NP = RP. -/
def CorrectingIsHard : Prop := ∀ α : ℝ, 0 < α → α < 1 / 2 → Correctable (WithinFraction α) → NP = RP

/-- The same holds for every `α > 0`, if the decoder is told the radius `w` and may return any codeword within it. -/
def FindingIsHard : Prop := ∀ α : ℝ, 0 < α → Findable α → NP = RP

/-! ## Deterministic hardness for unique witnesses -/

/-- **Theorem 1.3.** For `0 < α < 1/2`, bounded-distance decoding is complete for promise-UP under deterministic
polynomial-time many-one reductions. -/
def CompleteForPromiseUP : Prop := ∀ α : ℝ, 0 < α → α < 1 / 2 →
  InUP (BDD α) ∧ ∀ (X : Type) [Coded X] (A : PromiseProblem X), InUP A → A.ReducesTo (BDD α)

/-- **The only obstacle to a deterministic many-one reduction** from NP is that it would show NP = UP. -/
def DeterministicHardnessIff : Prop := ∀ α : ℝ, 0 < α → α < 1 / 2 → ((BDD α).NPHard ↔ NP = UP)

/-! ## Good codes -/

/-- **Theorem 1.4.** If a fraction `η` of errors can be corrected efficiently in every code of rate `R` and relative distance
`δ`, for any `R` below the Gilbert–Varshamov bound, then NP = RP. -/
def GoodCodesAreHard : Prop := ∀ (R : ℚ) (δ η : ℝ),
  0 < δ → δ < 1 / 2 → 0 < R → R < 1 - binaryEntropy δ → 0 < η → η < δ / 2 → Correctable (InGoodCode R δ η) → NP = RP

/-! ## One light word among heavy ones -/

/-- **Theorem 2.1.** In polynomial time, a quadratic system in `n` variables is turned into a code and a word of length `O(nʳ)`.
They have the four properties in `Reflects`, where light means relative weight at most `2⁻ʳ + ε`, and heavy means relative weight
from `γ r - ε` to `1/2 + ε`. -/
def OneLightWord : Prop := ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε →
  ∃ (f : QuadraticSystem → Instance) (c : ℕ), PolyTime f ∧ ∀ Q, 0 < (f Q).N ∧ (f Q).N ≤ c * (Q.n + 1) ^ r ∧
    Reflects Q (f Q).code (f Q).y (1 / 2 ^ r + ε) (Set.Icc (γ r - ε) (1 / 2 + ε))

/-- However light the light word is made, the others stay heavy. -/
def HeavyWordsStayHeavy : Prop := ∀ r, 0.2887 < γ r

/-! ## Converses -/

/-- Each implication above that ends in NP = RP or NP ⊆ P/poly also holds in the other direction. So the definitions ask nothing
contradictory of a decoder. -/
def Converses : Prop :=
  (∀ α : ℝ, NP = RP → (BDD α).InBPP) ∧
  (∀ α : ℝ, NP ⊆ PPoly → HasSmallCircuits (BDD α)) ∧
  (∀ α : ℝ, 0 < α → α < 1 / 2 → NP = RP → Correctable (WithinFraction α)) ∧
  (∀ α : ℝ, NP = RP → Findable α) ∧
  ∀ (R : ℚ) (δ η : ℝ), η < δ / 2 → NP = RP → Correctable (InGoodCode R δ η)

end DecodingHard
