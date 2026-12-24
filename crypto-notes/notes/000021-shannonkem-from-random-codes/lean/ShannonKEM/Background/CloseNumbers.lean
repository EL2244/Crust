import ShannonKEM.Background.Circuits.Elimination
/-! This file defines `Near a b c`, which says that the rational numbers `a` and `b` differ by at
most `c`. Its main result, `near_avg`, shows that if `f` and `g` differ by at most `h` at every
point, then their averages differ by at most the average of `h`. -/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {α β γ δ X D R M Ω S Tag Key : Type} {n Q : ℕ}
/-- The numbers `a` and `b` differ by at most `c`. -/
def Near (a b c : ℚ) : Prop := a - b ≤ c ∧ b - a ≤ c
/-- Two means differ by at most the mean of a pointwise bound on the difference. -/
theorem near_avg {f g h : α → ℚ} (q : ∀ a, Near (f a) (g a) (h a)) : Near (avg f) (avg g) (avg h) :=
  ⟨avg_sub f g ▸ avg_le fun a => (q a).1, avg_sub g f ▸ avg_le fun a => (q a).2⟩
end ShannonKEM
