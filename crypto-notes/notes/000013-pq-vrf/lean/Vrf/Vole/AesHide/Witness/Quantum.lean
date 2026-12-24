import Vrf.Vole.AesHide.Witness.Premises
import Vrf.Vole.AesHide.Statement.Quantum
/-! # The figure of the quantum bound -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Fintype

theorem quantumLevel : QuantumLevel := fun P W hk hn hc lo hi hW => by
  have a : crowd P 2 (2 ^ 64) ≤ 1 / 2 ^ 36 := (crowdFigure P hk).trans_eq (by
    rw [show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
  have c : (2 : ℝ) ≤ card P.G.Chal := by exact_mod_cast hc
  have l : (2 : ℝ) ^ 41 ≤ P.thr := by exact_mod_cast lo
  have u : (P.thr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  have c1 : 1 / (card P.G.Chal : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two c
  have c0 : 0 ≤ 1 / (card P.G.Chal : ℝ) := by positivity
  have b : (faker P).stuck ≤ 1 / 2 ^ 128 := (stuck_le P hi (by omega) _ rfl).trans (pow_small (by nlinarith) (by nlinarith) _ rfl)
  have k : (keys P : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hk
  have n : (nvHide P : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
  have t : ((2 ^ 64).choose 3 : ℝ) ≤ (2 ^ 64) ^ 3 := by exact_mod_cast Nat.choose_le_pow _ _
  have r : (5 + 2 * keys P) * √(W * (2 ^ 64 : ℕ) / 2 ^ 256) ≤ √(W / 2 ^ 169) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 5 + 2 * keys P by positivity), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2053 : ℝ) by linarith) 2)
      (by positivity)).trans ?_)
    push_cast; linarith
  rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rw [quantumErr]
  generalize ((2 ^ 64).choose (2 + 1) : ℝ) = x at t
  push_cast at *
  linarith
end Vrf.Vole.Cipher
