import CipherToDecoding.Definitions
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# Polynomial losses do not change the exponent

The reductions of Section 9 cost a polynomial in the block length and in the resources of the attacker that they are
given.
-/

namespace CipherToDecoding.Search
open Filter Shared

variable {f : ℕ → ℕ} {α β : ℝ}

/-- A polynomial in `n` is eventually below `2 ^ n ^ α`. -/
theorem eventually_poly_le_two_pow (poly : PolyBounded f) (pos : 0 < α) :
    ∀ᶠ n : ℕ in atTop, f n ≤ 2 ^ ⌈(n : ℝ) ^ α⌉₊ := by
  obtain ⟨a, bound⟩ := polyBounded_iff_le_pow.1 poly
  have large : ∀ᶠ n : ℕ in atTop, (n + 2) ^ a ≤ 2 ^ ⌈(n : ℝ) ^ α⌉₊ := by growth
  exact large.mono fun n => (bound n).trans

/-- A polynomial in `2 ^ O(n ^ α)` is eventually below `2 ^ n ^ β`, for any `β > α`. -/
theorem eventually_poly_le_subexp (poly : PolyBounded f) (k : ℕ) (pos : 0 < α) (lt : α < β) :
    ∀ᶠ n : ℕ in atTop, f (2 ^ (k * ⌈(n : ℝ) ^ α⌉₊)) ≤ subexp β n := by
  obtain ⟨a, bound⟩ := polyBounded_iff_le_pow.1 (poly.comp (PolyBounded.id.pow k))
  have large : ∀ᶠ n : ℕ in atTop, (2 ^ ⌈(n : ℝ) ^ α⌉₊ + 2) ^ a ≤ subexp β n := by
    unfold subexp
    growth
  exact large.mono fun n large => by rw [pow_mul']; exact (bound _).trans large

theorem subexp_pos (α : ℝ) (n : ℕ) : 0 < subexp α n := Nat.floor_pos.2 (Real.one_le_rpow one_le_two (by positivity))

theorem subexp_le_two_pow (α : ℝ) (n : ℕ) : subexp α n ≤ 2 ^ ⌈(n : ℝ) ^ α⌉₊ := by
  refine Nat.floor_le_of_le ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)

end CipherToDecoding.Search
