import AndGates.Definitions
import Shared.Probability.Basic
import Shared.Probability.Fourier.Cube

/-! # An additive function with values in `𝔽₂` is zero or balanced -/

namespace AndGates.Signs

variable {G : Type} [AddCommGroup G] {l : G → 𝔽₂}

/-- The signs of an additive function are a character, and so they add up to zero unless all are 1. -/
theorem sum_additive [Fintype G] (add : ∀ a b, l (a + b) = l a + l b) :
    ∑ a, bitSign (l a) = if ∀ a, l a = 0 then (Fintype.card G : ℝ) else 0 := by
  let ψ : AddChar G ℝ :=
    ⟨fun a => bitSign (l a), by simp [show l 0 = 0 by simpa using add 0 0], fun a b => by rw [add, bitSign_add]⟩
  exact ψ.sum_eq_ite.trans <|
    if_congr (AddChar.eq_zero_iff.trans (forall_congr' fun a => bitSign_injective.eq_iff' bitSign_zero)) rfl rfl

theorem sum_additive_nonneg [Fintype G] (add : ∀ a b, l (a + b) = l a + l b) : 0 ≤ ∑ a, bitSign (l a) := by
  rw [sum_additive add]
  positivity

theorem ex_additive [Finite G] (add : ∀ a b, l (a + b) = l a + l b) {zero : Prop} [Decidable zero]
    (iff : (∀ a, l a = 0) ↔ zero) : ((unif G).ex fun a => bitSign (l a)) = if zero then 1 else 0 := by
  have := Fintype.ofFinite G
  rw [ex_unif, sum_additive add]
  by_cases h : zero <;> simp [iff, h]

end AndGates.Signs
