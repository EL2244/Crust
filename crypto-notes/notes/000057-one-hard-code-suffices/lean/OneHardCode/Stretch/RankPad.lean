import OneHardCode.Objects.MinRank

/-! # Pads on families of matrices

This is what Step 2 uses of common-support pads: the rank of each member of the noise, and not the common support. They are
constructed in the file `CommonSupport`. -/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Filter

/-- Any family of `Q` matrices can be hidden as a public affine function of `K` secret bits, up to rank `r` in each member. -/
def RankPad (Q l K r : ℕ) (ε : ℝ) : Prop :=
  Hides ε fun (U : Fin Q → Square l) (P : (Fin K → Fin Q → Square l) × (Fin Q → Square l)) =>
    ∃ s, ∀ q, (U q + P.2 q + codeword P.1 s q).rank ≤ r

/-- Noise of relative rank `2 ^ (-g)` needs only `2 ^ O(g)` secret bits, however many and however large the members are. -/
def RankPads : Prop :=
  ∃ χ : ℕ, ∀ C : ℕ, ∃ A : ℕ, ∀ᶠ g : ℕ in atTop, ∀ l, A * g ≤ l → l ≤ g * Nat.log 2 g ^ 4 →
    RankPad (2 ^ (C * g)) l (2 ^ (χ * g)) (2 ^ (l - g)) (1 / 2 ^ (g * Nat.log 2 g ^ 8))

end OneHardCode.Stretch
