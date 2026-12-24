import ShamirLeakage.Definitions.Relations

/-! # The inverse statement (Definition 14.1) -/

namespace ShamirLeakage

open Finset

/-- The paper's `Inverse(d, C)`: unless the average of the product is tiny, most of the functions correlate with the
phases of one relation. -/
def InverseHolds (d C k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k →
    ∀ ψ : ZMod p → ZMod p → ℂ, (∀ z x, ‖ψ z x‖ ≤ 1) → 2⁻¹ ^ (C * k) ≤ ‖productMean I k ψ‖ →
      ∃ R : Relation I d k, #{z ∈ I | ‖corr (ψ z) (R.poly z)‖ < 2⁻¹ ^ (240 * C * (d + 1))} ≤ k / 6

end ShamirLeakage
