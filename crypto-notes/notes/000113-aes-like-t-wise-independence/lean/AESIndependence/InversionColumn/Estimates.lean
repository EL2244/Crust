import AESIndependence.InversionColumn.OneEquation
import AESIndependence.InversionColumn.ThreeWords

/-! # The error terms, for bytes and for larger words -/

namespace AESIndependence.InversionColumn

variable {q x : ℝ} {a : ℕ}

theorem gaussError_byte : gaussError 256 4 ≤ 0.003953 := by norm_num [gaussError]

theorem gaussError_le (hq : 512 ≤ q) (hx : 0 ≤ x) (root : 1 ≤ x ^ 2 * q) : gaussError q a ≤ 1.004 * x := by
  have h₁ : 0 < q - 1 := by linarith
  have h₂ : 0 < q - 2 := by linarith
  have small : √q / (q - 1) ≤ 1 := (div_le_one h₁).2 (Real.sqrt_le_iff.2 ⟨h₁.le, by nlinarith⟩)
  have large : √q ≤ x * q := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) small)).trans ?_
  rw [div_le_iff₀ h₂]
  linarith [mul_le_mul_of_nonneg_left hq hx]

theorem formBound_byte : (256 / (256 - 1)) ^ 4 * formBound 256 ≤ 0.0168 := by
  have root : √(3 / 256) ≤ 0.1083 := Real.sqrt_le_iff.2 (by norm_num)
  rw [formBound]
  linarith

theorem formBound_le (hq : 512 ≤ q) (ha : a + 1 ≤ q) : (q / (q - 1)) ^ a * formBound q ≤ 12 / q := by
  have pos : 0 < q - 1 := by linarith
  have root : √(3 / q) ≤ 0.08 := Real.sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ (by linarith)).2 (by linarith)⟩
  have power : (q / (q - 1)) ^ a ≤ 2.72 := calc
    _ = (1 + 1 / (q - 1)) ^ a := by rw [one_add_div pos.ne', sub_add_cancel]
    _ ≤ Real.exp (1 / (q - 1)) ^ a :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (q - 1))]) a
    _ ≤ Real.exp 1 := by rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_one pos]; linarith
    _ ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  refine (mul_le_mul_of_nonneg_right power (by unfold formBound; positivity)).trans ?_
  rw [formBound, ← mul_div_assoc, div_le_div_iff₀ pos (by linarith)]
  nlinarith

end AESIndependence.InversionColumn
