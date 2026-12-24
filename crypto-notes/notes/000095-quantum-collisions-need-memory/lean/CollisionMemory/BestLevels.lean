import CollisionMemory.Parameters
import Shared.LinearAlgebra.Logb

/-!
# The best number of levels (after Theorem 3.3)

The logarithm of the loss is about `(lg T) / h + h lg ℓ`. The two terms balance at `h = √(lg T / lg ℓ)`.
-/

namespace CollisionMemory
open Real

theorem size_of_loss : SizeOfLoss := by
  refine ⟨80, fun T S ℓ S1 ST ℓ2 => ?_⟩
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast S1.trans ST
  replace ℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast ℓ2
  have a0 : 0 ≤ logb 2 T := logb_nonneg one_lt_two T1
  have b1 : 1 ≤ logb 2 ℓ := (le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by rwa [rpow_one])
  have hT := (logb_le_iff_le_rpow one_lt_two (zero_lt_one.trans_le T1)).1 le_rfl
  have hℓ := (logb_le_iff_le_rpow one_lt_two (two_pos.trans_le ℓ2)).1 le_rfl
  generalize logb 2 T = a at *
  generalize logb 2 ℓ = b at *
  have b0 : 0 < b := by linarith
  have r0 := sqrt_nonneg (a * b)
  have square := mul_self_sqrt (mul_nonneg a0 b0.le)
  generalize √(a * b) = r at *
  obtain ⟨h, h1, enough, few⟩ : ∃ h : ℕ, 1 ≤ h ∧ r ≤ h * b ∧ h * b ≤ r + b := by
    have below := (le_div_iff₀ b0).1 (Nat.floor_le (div_nonneg r0 b0.le))
    have above := (div_lt_iff₀ b0).1 (Nat.lt_floor_add_one (r / b))
    exact ⟨⌊r / b⌋₊ + 1, Nat.succ_pos _, by push_cast; linarith, by push_cast; linarith⟩
  have h0 : (0 : ℝ) < h := Nat.cast_pos.2 h1
  have root : (T / S : ℝ) ^ (1 / h : ℝ) ≤ (2 : ℝ) ^ r := by
    refine (rpow_le_rpow (by positivity) ((div_le_self (by positivity) (by exact_mod_cast S1)).trans hT) (by positivity)).trans ?_
    rw [← rpow_mul zero_le_two, mul_one_div]
    exact rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_iff₀ h0).2 (le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left enough r0]) b0))
  have segments : (⌈(T / S : ℝ) ^ (1 / h : ℝ)⌉₊ : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    rw [rpow_add two_pos, rpow_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (T / S : ℝ) ^ (1 / h : ℝ) by positivity), one_le_rpow one_le_two r0]
  have logarithm : (3072 * ℓ : ℝ) ≤ (2 : ℝ) ^ (b + (12 : ℕ)) := by
    rw [rpow_add two_pos, rpow_natCast]
    linarith
  refine ⟨h, h1, ?_⟩
  calc W T S h ℓ ≤ S * T ^ 2 * ((2 : ℝ) ^ (r + 1)) ^ 2 * ((2 : ℝ) ^ (b + (12 : ℕ))) ^ (2 * h + 4) := by unfold W; gcongr
    _ = S * T ^ 2 * (2 : ℝ) ^ ((r + 1) * (2 : ℕ) + (b + (12 : ℕ)) * (2 * h + 4 : ℕ)) := by
      rw [mul_assoc, ← rpow_mul_natCast zero_le_two, ← rpow_mul_natCast zero_le_two, ← rpow_add two_pos]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
      push_cast
      linarith [le_mul_of_one_le_right h0.le b1]

end CollisionMemory
