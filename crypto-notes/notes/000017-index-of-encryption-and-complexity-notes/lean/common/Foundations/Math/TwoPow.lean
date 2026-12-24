import Foundations.Math.Sizes

/-! Proves that if a finite type has at most W^Λ elements, then there are at most W^(kΛ) k-tuples over it. -/

noncomputable section

namespace Pke

variable {x y k m n s : ℕ}

theorem card_fun_le_pow {X : Type} [Fintype X] {W Λ : ℕ} (h : Fintype.card X ≤ W ^ Λ) (k : ℕ) :
    Fintype.card (Fin k → X) ≤ W ^ (k * Λ) := by
  rw [Fintype.card_fun, Fintype.card_fin, mul_comm]
  exact pow_le_pow_mul h k

end Pke
