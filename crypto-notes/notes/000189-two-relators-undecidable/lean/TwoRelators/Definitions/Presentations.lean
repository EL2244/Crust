import Mathlib

/-! # Finite presentations -/

namespace TwoRelators

/-- A word in `k` generators. As in Mathlib's `FreeGroup`, the letter `(x, true)` is `x`, and `(x, false)` is `x⁻¹`. -/
abbrev Word (k : ℕ) : Type := List (Fin k × Bool)

/-- A word with its generators written as plain numbers, for an algorithm that has to serve all `k`. -/
def Word.numbered {k : ℕ} (w : Word k) : List (ℕ × Bool) := w.map fun l => (l.1.val, l.2)

/-- The group with `k` generators and the relators `R`. -/
abbrev Presented {k : ℕ} (R : List (Word k)) : Type := PresentedGroup (FreeGroup.mk '' {r | r ∈ R})

/-- `G` is isomorphic to a subgroup of `H`. -/
def Embeds (G H : Type) [Group G] [Group H] : Prop := ∃ f : G →* H, Function.Injective f

/-- The two relators of `⟨p, t ∣ p⁻² tⁿ p² = tⁿ⁺¹, (p W(t, p²))³ = p²⟩`. -/
def balancedRelators (n : ℕ) (W : Word 2) : Fin 2 → FreeGroup (Fin 2) :=
  let p : FreeGroup (Fin 2) := .of 0
  let t : FreeGroup (Fin 2) := .of 1
  ![(p ^ 2)⁻¹ * t ^ n * p ^ 2 / t ^ (n + 1), (p * FreeGroup.lift ![t, p ^ 2] (.mk W)) ^ 3 / p ^ 2]

/-- The group `⟨p, t ∣ p⁻² tⁿ p² = tⁿ⁺¹, (p W(t, p²))³ = p²⟩` of equation (1.1). -/
abbrev BalancedGroup (n : ℕ) (W : Word 2) : Type := PresentedGroup (Set.range (balancedRelators n W))

end TwoRelators
