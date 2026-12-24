import Shared.LinearAlgebra.Logb

/-! # Pointwise rules of the tactic `growth`

They express other operations by sums, products, real powers and logarithms: exactly, up to rounding, or from one side. -/

open Real

namespace Shared.Growth.Rules

variable (a b : ℕ) (i j : ℤ) (x y : ℝ)

theorem nat_add : ((a + b : ℕ) : ℝ) = a + b := Nat.cast_add ..
theorem nat_succ : (a.succ : ℝ) = a + 1 := Nat.cast_succ _
theorem nat_mul : ((a * b : ℕ) : ℝ) = a * b := Nat.cast_mul ..
theorem nat_pow : ((a ^ b : ℕ) : ℝ) = (a : ℝ) ^ b := Nat.cast_pow ..
theorem nat_max : ((max a b : ℕ) : ℝ) = max (a : ℝ) b := Nat.cast_max ..
theorem nat_min : ((min a b : ℕ) : ℝ) = min (a : ℝ) b := Nat.cast_min ..
theorem nat_sub : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total a b with h | h <;> simp [h, Nat.sub_eq_zero_of_le, Nat.cast_sub]
theorem nat_log2 : (a.log2 : ℝ) = Nat.log 2 a := by rw [Nat.log2_eq_log_two]
theorem int_nat : ((a : ℤ) : ℝ) = a := Int.cast_natCast _
theorem int_neg : ((-i : ℤ) : ℝ) = -i := Int.cast_neg _
theorem int_add : ((i + j : ℤ) : ℝ) = i + j := Int.cast_add ..
theorem int_sub : ((i - j : ℤ) : ℝ) = i - j := Int.cast_sub ..
theorem int_mul : ((i * j : ℤ) : ℝ) = i * j := Int.cast_mul ..
theorem real_sub : x - y = x + -y := sub_eq_add_neg ..
theorem real_div : x / y = x * y⁻¹ := div_eq_mul_inv ..
theorem real_logb : logb x y = log y / log x := rfl
theorem real_sqrt : √x = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow _
theorem real_pow : x ^ a = x ^ (a : ℝ) := (rpow_natCast ..).symm
theorem real_zpow : x ^ i = x ^ (i : ℝ) := (rpow_intCast ..).symm
theorem real_min : min x y = -max (-x) (-y) := by rw [max_neg_neg, neg_neg]

theorem round_floor : |(⌊x⌋₊ : ℝ) - max x 0| ≤ 1 := by
  rcases le_total x 0 with h | h
  · simp [h, Nat.floor_of_nonpos h]
  · rw [max_eq_left h]; exact abs_le.2 ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le h]⟩

theorem round_ceil : |(⌈x⌉₊ : ℝ) - max x 0| ≤ 1 := by
  rcases le_total x 0 with h | h
  · simp [h, Nat.ceil_eq_zero.2 h]
  · rw [max_eq_left h]; exact abs_le.2 ⟨by linarith [Nat.le_ceil x], by linarith [Nat.ceil_lt_add_one h]⟩

theorem round_int_floor : |(⌊x⌋ : ℝ) - x| ≤ 1 :=
  abs_le.2 ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

theorem round_int_ceil : |(⌈x⌉ : ℝ) - x| ≤ 1 :=
  abs_le.2 ⟨by linarith [Int.le_ceil x], by linarith [Int.ceil_lt_add_one x]⟩

theorem round_div : |((a / b : ℕ) : ℝ) - a / b| ≤ 1 := by
  simpa only [Nat.floor_div_eq_div, max_eq_left (by positivity : (0 : ℝ) ≤ a / b)] using round_floor (a / b)

theorem round_sqrt : |(a.sqrt : ℝ) - √a| ≤ 1 :=
  abs_le.2 ⟨by linarith [@real_sqrt_le_nat_sqrt_succ a], by linarith [@nat_sqrt_le_real_sqrt a]⟩

private theorem logb_nat_nonneg : 0 ≤ logb b a := div_nonneg (log_natCast_nonneg a) (log_natCast_nonneg b)

theorem round_log : |(Nat.log b a : ℝ) - logb b a| ≤ 1 := by
  simpa only [natFloor_logb_natCast, max_eq_left (logb_nat_nonneg a b)] using round_floor (logb b a)

theorem round_clog : |(Nat.clog b a : ℝ) - logb b a| ≤ 1 := by
  simpa only [natCeil_logb_natCast, max_eq_left (logb_nat_nonneg a b)] using round_ceil (logb b a)

variable {a b x} in
theorem abs_of_nat (h : a ≤ b) : |(a : ℝ)| ≤ b := by simpa using h

variable {a b x} in
theorem abs_of_real (h : (a : ℝ) ≤ x) : |(a : ℝ)| ≤ x := by simpa using h

variable {a b} in
theorem le_of_nat (h : a ≤ b) : (a : ℝ) ≤ b := Nat.cast_le.2 h

variable {x} in
theorem inv_neg_of_neg (h : x < 0) : x⁻¹ < 0 := inv_lt_zero.2 h

theorem upper_sub : |((a - b : ℕ) : ℝ)| ≤ a := abs_of_nat (Nat.sub_le ..)
theorem upper_div : |((a / b : ℕ) : ℝ)| ≤ a := abs_of_nat (Nat.div_le_self ..)
theorem upper_mod : |((a % b : ℕ) : ℝ)| ≤ a := abs_of_nat (Nat.mod_le ..)
theorem upper_min_left : |((min a b : ℕ) : ℝ)| ≤ a := abs_of_nat (min_le_left ..)
theorem upper_min_right : |((min a b : ℕ) : ℝ)| ≤ b := abs_of_nat (min_le_right ..)
theorem upper_choose : |(a.choose b : ℝ)| ≤ (a ^ b : ℕ) := abs_of_nat (Nat.choose_le_pow ..)
theorem upper_factorial : |(a.factorial : ℝ)| ≤ (a ^ a : ℕ) := abs_of_nat (Nat.factorial_le_pow _)

theorem lower_factorial : (a : ℝ) ^ a / exp a ≤ a.factorial := by
  have := pow_div_factorial_le_exp (a : ℝ) a.cast_nonneg a
  rwa [div_le_iff₀ (Nat.cast_pos.2 a.factorial_pos), ← div_le_iff₀' (exp_pos _)] at this

end Shared.Growth.Rules
