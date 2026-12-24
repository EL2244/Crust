import AffineExtractors.Formula
import AffineExtractors.Statements
import Shared.LinearAlgebra.Numerical

/-!
# How many copies fit

For the least admissible degree `R = 7T(T + 1)`, the formula has at most `(19 T²) ^ 3.325` variables, since
`log 10 < 3.325`. So one survivor takes up at most `2²¹ T ^ 9.65` positions of the circle.
-/

namespace AffineExtractors

open Real

theorem leaves_le_rpow {R : ℕ} (pos : 0 < R) : leaves R ≤ (2 * R : ℝ) ^ (3.325 : ℝ) :=
  calc (leaves R : ℝ) ≤ 10 ^ (R.log2 + 1) := by exact_mod_cast leaves_le_ten_pow Nat.lt_log2_self.le
    _ ≤ (2 ^ (3.325 : ℝ)) ^ (R.log2 + 1) := pow_le_pow_left₀ (by norm_num) (by numerical) _
    _ = (2 ^ (R.log2 + 1)) ^ (3.325 : ℝ) := rpow_pow_comm zero_le_two ..
    _ ≤ (2 * R : ℝ) ^ (3.325 : ℝ) := rpow_le_rpow (by positivity)
        (by have := Nat.log2_self_le pos.ne'; exact_mod_cast (by omega : 2 ^ (R.log2 + 1) ≤ 2 * R)) (by norm_num)

/-- **Inequality (8.3).** -/
theorem many_copies : ManyCopies := fun n T hT => by
  generalize hR : 7 * T * (T + 1) = R
  have square := Nat.mul_le_mul_left T hT
  have degree : (2 * R : ℝ) ≤ 19 * T ^ 2 := by exact_mod_cast (by linarith : 2 * R ≤ 19 * T ^ 2)
  have blocks : (R + 12 : ℝ) ≤ 21 * T ^ 2 := by exact_mod_cast (by linarith : R + 12 ≤ 21 * T ^ 2)
  have formula := (leaves_le_rpow (R := R) (by linarith)).trans (rpow_le_rpow (by positivity) degree (by norm_num))
  have pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have survivor : ((R + 12) * (3 * T * leaves R) : ℝ) ≤ 2 ^ 21 * T ^ (9.65 : ℝ) :=
    calc _ ≤ 21 * T ^ 2 * (3 * T * (19 * T ^ 2 : ℝ) ^ (3.325 : ℝ)) := by gcongr
      _ = 63 * 19 ^ (3.325 : ℝ) * T ^ (9.65 : ℝ) := by
          rw [show (9.65 : ℝ) = (3 : ℕ) + (2 : ℕ) * 3.325 by norm_num, rpow_add pos, rpow_mul pos.le, rpow_natCast,
            rpow_natCast, mul_rpow (by norm_num) (by positivity)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by numerical) (by positivity)
  have floor := Nat.lt_mul_div_succ n (b := (R + 12) * (3 * T * leaves R))
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (leaves_pos R)))
  rw [← Nat.div_div_eq_div_mul, ← copies] at floor
  rw [sub_lt_iff_lt_add, div_lt_iff₀' (by positivity)]
  exact lt_of_lt_of_le (by exact_mod_cast floor) (mul_le_mul_of_nonneg_right survivor (by positivity))

end AffineExtractors
