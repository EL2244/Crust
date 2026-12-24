import TriangleKeys.Protocol.Field

/-! # `𝕂` is the field of Section 8.1 -/

namespace TriangleKeys

/-- The field of the values has `2 ^ κ` elements, where `κ` is the least number of the form `2 · 3 ^ j` with `κ ≥ ℓ ^ 2`. -/
theorem field_of_values (ℓ : ℕ) : ∃ κ, IsLeast {κ | ℓ ^ 2 ≤ κ ∧ ∃ j : ℕ, κ = 2 * 3 ^ j} κ ∧ Nat.card (𝕂 ℓ) = 2 ^ κ := by
  have enough : (ℓ ^ 2 + 1) / 2 ≤ halfDegree ℓ := Nat.le_pow_clog (by norm_num) _
  refine ⟨2 * halfDegree ℓ, ⟨⟨by omega, _, rfl⟩, ?_⟩, 𝕂.card⟩
  rintro _ ⟨le, j, rfl⟩
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right three_pos (Nat.clog_le_of_le_pow (by omega)))

end TriangleKeys
