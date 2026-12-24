import Shared.LinearAlgebra.Logb

/-! # The parameter `k` -/

namespace NoQuantumKEM
open Real (logb)

/-- Both attacks ignore events of probability `2⁻ᵏ`, even after a union bound over `2 ^ S` keys. This takes
`k = O(S + log (1 / δ))`. -/
theorem exists_margin {S : ℕ} {δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ k : ℕ, S ≤ k ∧ 6 * 2 ^ S / 2 ^ k ≤ δ / 16 ∧ k ≤ 9 * (S + logb 2 (1 / δ)) := by
  have log_nonneg : 0 ≤ logb 2 (1 / δ) := Real.logb_nonneg one_lt_two ((one_le_div hδ).2 hδ1)
  have enough : 1 / δ ≤ 2 ^ ⌈logb 2 (1 / δ)⌉₊ := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact Nat.le_ceil _
  refine ⟨S + 7 + ⌈logb 2 (1 / δ)⌉₊, by omega, ?_, ?_⟩
  · calc _ = (6 : ℝ) / 128 / 2 ^ ⌈logb 2 (1 / δ)⌉₊ := by rw [pow_add, pow_add]; field_simp; norm_num
      _ ≤ 6 / 128 / (1 / δ) := by gcongr
      _ ≤ δ / 16 := by rw [div_div_eq_mul_div]; linarith
  · push_cast
    linarith [Nat.ceil_lt_add_one log_nonneg, (Nat.one_le_cast (α := ℝ)).2 hS]

end NoQuantumKEM
