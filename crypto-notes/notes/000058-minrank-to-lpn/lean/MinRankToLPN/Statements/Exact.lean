import MinRankToLPN.Definitions
import PlainMinRank.Definitions.Primitives

/-! # The reduction at one size -/

noncomputable section
namespace MinRankToLPN
open PlainMinRank Filter

/-- **Theorem 8.1.** Let `log S` be at most a small power of `k`. If the three primitives exist with
hardness `k ^ C * S ^ 4`, at sizes from `k ^ (1 / B)` up to at most `k ^ B`, then LPN with `k` unknowns has hardness `S`. The degree of the field
and the number of equations may be anything up to `k ^ b`. (The size parameter `t` of the primitives is `k` itself.) -/
def PrimitivesImplyLPN : Prop :=
  ∀ (𝒞 : Circuits) (κ : Constants) (b : ℕ) (π : ℝ), 0 < π → π < 1 → ∃ B C : ℕ, 0 < B ∧ ∀ᶠ k : ℕ in atTop,
    ∀ S > 0, Nat.log 2 S ^ C ≤ k → 𝒞.HasPrimitives κ B (Nat.log 2 k) (k ^ C * S ^ 4) (1 / (k ^ C * S ^ 4 : ℕ)) →
    ∀ K : BinaryField, K.degree ≤ k ^ b → ∀ D ≤ k ^ b, 𝒞.LooksUniform (K.lpn k D π) S (1 / S)

end MinRankToLPN
