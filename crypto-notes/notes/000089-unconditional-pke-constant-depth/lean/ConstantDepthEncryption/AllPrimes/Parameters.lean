import Shared.LinearAlgebra.GrowthTactic

/-!
# The parameters (Section 6.1)

They are functions of `ℓ = ⌊log n⌋`, which plays the part of the paper's `λ`. Their constants differ from the paper's, since our
circuits are formulas and so are larger by a fixed power.
-/

noncomputable section

namespace ConstantDepthEncryption

open Filter Real

/-- The number `m` of executions. All sizes are polynomial in it. -/
def executions (ℓ : ℕ) : ℕ := 2 ^ (ℓ / 100)

/-- The number `H` of factors that a product level removes. A polynomial has at most `H²` coefficients. -/
abbrev arity (ℓ : ℕ) : ℕ := ⌊(ℓ : ℝ) ^ (1 / 5 : ℝ)⌋₊ + 1

/-- The number `C` of phases. The tree has at most `C²` levels. -/
def phaseCount (ℓ : ℕ) : ℕ := Nat.sqrt (Nat.log 2 ℓ / 4)

/-- The field for the prime `p` has `p ^ s` elements, with this even `s`. -/
def fieldDegree (ℓ : ℕ) : ℕ := 2 * arity ℓ ^ 2

/-- The inequalities that make the scheme work, for all the primes below `H` at once. -/
structure Large (ℓ : ℕ) : Prop where
  degree : (arity ℓ ^ 2) ^ 2 ≤ ℓ
  height : 256 * (phaseCount ℓ ^ 2 + 1) ≤ ℓ
  /-- The field has room for the points of the last level. -/
  room : (ℓ ^ 6) ^ 2 ^ phaseCount ℓ ^ 2 ≤ 2 ^ fieldDegree ℓ
  /-- The choices along one path fit in a lookup table. -/
  path : ((arity ℓ ^ fieldDegree ℓ) ^ (arity ℓ ^ 2 + 1)) ^ (phaseCount ℓ ^ 2 + 1) ≤ executions ℓ

theorem two_pow_height_le {ℓ : ℕ} (pos : 0 < ℓ) : ((2 ^ phaseCount ℓ ^ 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ (1 / 4 : ℝ) := by
  have : (2 ^ phaseCount ℓ ^ 2) ^ 4 ≤ ℓ := by
    have := Nat.sqrt_le' (Nat.log 2 ℓ / 4)
    rw [← pow_mul]
    exact Nat.pow_le_of_le_log pos.ne' (by rw [phaseCount]; omega)
  rw [one_div, le_rpow_inv_iff_of_pos (by positivity) ℓ.cast_nonneg four_pos]
  exact_mod_cast this

theorem eventually_large : ∀ᶠ ℓ in atTop, Large ℓ := by
  have room (width : ℕ → ℕ) (narrow : ∀ᶠ ℓ in atTop, (width ℓ : ℝ) ≤ (ℓ : ℝ) ^ (1 / 4 : ℝ)) :
      ∀ᶠ ℓ in atTop, (ℓ ^ 6) ^ width ℓ ≤ 2 ^ fieldDegree ℓ := by growth
  have degree : ∀ᶠ ℓ in atTop, (arity ℓ ^ 2) ^ 2 ≤ ℓ := by growth
  have height : ∀ᶠ ℓ in atTop, 256 * (phaseCount ℓ ^ 2 + 1) ≤ ℓ := by growth
  have path : ∀ᶠ ℓ in atTop, arity ℓ ^ (fieldDegree ℓ * (arity ℓ ^ 2 + 1) * (phaseCount ℓ ^ 2 + 1)) ≤ executions ℓ := by growth
  filter_upwards [degree, height, room _ ((eventually_gt_atTop 0).mono fun _ => two_pow_height_le), path]
    with ℓ degree height room path
  exact ⟨degree, height, room, by rwa [← pow_mul, ← pow_mul, ← mul_assoc]⟩

end ConstantDepthEncryption
