import SemiHonest.Deterministic.Tests
import Shared.ProofSystems.Communication

/-! # What one step of the new protocol has to do -/

noncomputable section
namespace SemiHonest.Deterministic

variable {X Y O : Type}

/-- The conclusion of Proposition 8.10. The public-coin protocol `step` cuts the table into rectangles, none of which has more
than `1 - τ` of the weight `ρ`, and it separates any two adjacent cells with probability at most `δ`. -/
structure IsStep (dom : Set (X × Y)) (f : X → Y → O) (ρ : Law (X × Y)) (bits : ℕ) (τ δ : ℝ)
    (step : Law (Communication.Protocol X Y Unit)) : Prop where
  cost : ∀ T ∈ step.support, T.cost ≤ bits
  balanced : ∀ T ∈ step.support, ∀ w, (ρ.pr fun e => T.transcript e.1 e.2 = w) ≤ 1 - τ
  separates : ∀ i e e', Adjacent dom f i e e' → (step.pr fun T => T.transcript e.1 e.2 ≠ T.transcript e'.1 e'.2) ≤ δ

end SemiHonest.Deterministic
