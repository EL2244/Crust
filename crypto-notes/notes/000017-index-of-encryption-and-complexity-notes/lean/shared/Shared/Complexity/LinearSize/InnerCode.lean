import Shared.Algebra.Codes.GilbertVarshamov
import Shared.Complexity.Definitions.Bits
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Estimates

/-! # A matrix that compresses by four and doubles the weight of every light vector -/

noncomputable section
namespace Complexity
open Matrix

theorem ballVolume_le_two_pow (j r : ℕ) : Code.ballVolume 2 (2 ^ j * r) r ≤ 2 ^ ((j + 2) * r) := by
  obtain rfl | pos := r.eq_zero_or_pos
  · simp [Code.ballVolume_two]
  have nonzero : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  suffices (Code.ballVolume 2 (2 ^ j * r) r : ℝ) ≤ 2 ^ ((j + 2) * r) by exact_mod_cast this
  calc (Code.ballVolume 2 (2 ^ j * r) r : ℝ) ≤ (Real.exp 1 * (2 ^ j * r : ℕ) / r) ^ r := by
        rw [Code.ballVolume_two, Nat.cast_sum]
        exact Nat.sum_choose_le_exp_mul_div_pow (Nat.le_mul_of_pos_left r (Nat.two_pow_pos j))
    _ = (2 ^ j * Real.exp 1) ^ r := by push_cast; congr 1; field_simp
    _ ≤ (2 ^ j * 2 ^ 2) ^ r := by gcongr; linarith [Real.exp_le_one_add_add_sq le_rfl]
    _ = 2 ^ ((j + 2) * r) := by rw [← pow_add, ← pow_mul]

/-- Take the syndrome under one Gilbert-Varshamov code, and encode it with another. -/
theorem exists_doubling_matrix (ι : Type) [Fintype ι] {s : ℕ} (card : Fintype.card ι = 128 * s) :
    ∃ M : Matrix (Fin (32 * s)) ι F2, ∀ z, hammingNorm z ≤ s → 2 * hammingNorm z ≤ hammingNorm (M *ᵥ z) := by
  obtain ⟨H, detects⟩ := LinearCode.exists_parityCheck_weight (F := F2) (ι := ι) (m := 9 * s) (r := s) <| by
    rw [ZMod.card, card]
    exact (ballVolume_le_two_pow 7 s).trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))
  obtain ⟨G, spreads⟩ := LinearCode.exists_generator_weight (F := F2) (ι := Fin (32 * s)) (k := 9 * s) (r := 2 * s) <| by
    rw [ZMod.card, Fintype.card_fin, show 32 * s = 2 ^ 4 * (2 * s) by omega]
    refine (Nat.mul_le_mul_left _ (ballVolume_le_two_pow 4 (2 * s))).trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right one_lt_two (by omega)
  refine ⟨Gᵀ * H, fun z light => ?_⟩
  obtain rfl | nonzero := eq_or_ne z 0
  · simp
  have heavy := spreads (H *ᵥ z) fun zero => nonzero (detects z zero light)
  rw [← mulVec_mulVec, mulVec_transpose]
  omega

end Complexity
