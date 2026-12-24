import Shared.Probability.PMF
import QuantumEvenMansour.Definitions
import QuantumEvenMansour.Basic.Computable

/-! # The quantity Δ, and the round keys of the two arrangements -/

noncomputable section
namespace QuantumEvenMansour
variable {n r : ℕ} {Key : Type} [Fintype Key]

/-- Δ(q) ≤ δ. -/
def GapAtMost (model : Model) (k : Key → Fin (r + 1) → Block n) (q : ℕ) (δ : ℝ) : Prop :=
  ∀ A : Attacker n r q Key Bool model, √(realAcceptance k A) ≤ √(idealAcceptance A) + δ

/-- The hypothesis on the round keys, in the terms that the proof uses. -/
theorem isUniform_iff [Nonempty Key] {α : Type} [Fintype α] [Nonempty α] {f : Key → α} :
    IsUniform f ↔ law f = unif α := by
  rw [← Law.toPMF_injective.eq_iff, law, Law.toPMF_map, Law.toPMF_unif, Law.toPMF_unif, IsUniform]

/-- The round keys k₀, …, kᵣ, k₀, … in cyclic order. -/
def cyclicKeys (k : Fin (r + 1) → Block n) (i : ℕ) : Block n := k (Fin.ofNat (r + 1) i)

/-- The keys of two segments of length `ℓ`: 2ℓ − 2 consecutive round keys, from number `first` on. No key is added before
the first round of a segment. -/
def segmentKeys (k : Fin (r + 1) → Block n) (ℓ first : ℕ) (b : Bool) : ℕ → Block n
  | 0 => 0
  | c + 1 => cyclicKeys k (first + (if b then ℓ - 1 else 0) + c)

end QuantumEvenMansour
