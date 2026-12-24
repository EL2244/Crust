import PlainMinRank.Decomposition.Parameters

/-!
# From common-support pads to noise of very low rank (Section 10)

The noise of a common-support pad is only slightly below full rank. It is brought far below in three steps.

1. Such pads are applied many times, to the cores of a tensor train (`Descriptions`, `Trains`, `NarrowPads`). That gives pads
   whose noise is *narrow*: a sum of terms that each have very low rank at one cut.
2. Garbling makes their public tensors independent of the noise (`Independent`).
3. The blow-up then makes the matrices as large as we like, with the same few public tensors (`Independent`).
-/

noncomputable section
namespace PlainMinRank
open Exponents

variable {𝒟 : Tests} {ε : ℝ} {ρ lam c M F ν z n h : ℕ}

/-- **Proposition 10.1.** There is a pseudorandom family of `2 ^ n` matrices of side `2 ^ h` that is spanned by `2 ^ (3ν)` uniform
matrices, up to noise of rank `2 ^ (h - z)` at each cut. The middle may be `F - 2` times as long as `ν`. -/
theorem Tests.CanDecompose.decomposition (can : 𝒟.CanDecompose ε ρ lam c M F ν z) (middle : n + 2 * ν ≤ F * ν) (ends : ν ≤ h)
    (fits : h ≤ F * ν) : 𝒟.Decomposition ((2 ^ (3 * h) : ℕ) * ε) n (2 ^ h) (2 ^ (3 * ν)) (2 ^ (h - z)) := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le' ends
  obtain ⟨hρ, hl, -, -, hF⟩ := can.valid
  have pads (a : ℕ) := can.narrow_pad (a := a) middle
  obtain ⟨K, few, garbled⟩ :=
    can.productPad (χ := 200 * lam * F * ρ) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hρ) (by linarith [can.small]) pads
  rw [pow_add 2 R]
  refine (garbled.decomposition (hasTiling_two_pow R)).mono ?_ ((Nat.mul_le_mul_right _ few).trans_eq (by ring)) ?_
  · rw [← mul_assoc, ← Nat.cast_mul, ← pow_add, ← pow_add]
    exact loss_le can.nonneg (le (by omega)) rfl
  · -- The blow-up loses a factor of about `2 ^ (4 √R)`, out of the gain `2 ^ (2z)`.
    have root : 7 * Nat.sqrt R ≤ z := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by linarith [Nat.sqrt_le' R, can.width_le])
    exact mul_le le_rfl le_rfl (by have := can.z_large; have := can.z_le; omega)

end PlainMinRank
