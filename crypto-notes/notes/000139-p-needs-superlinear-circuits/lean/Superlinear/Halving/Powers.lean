import Superlinear.Gates.Numbers
import Superlinear.Indicator

/-! # Comparing powers of two

Most sizes and errors in the halving argument are rounded to powers of two. So the inequalities between them are linear
inequalities between their exponents. -/

namespace Superlinear
open Complexity Finset
variable {a b c : ℕ}

theorem two_pow_div_le (h : a ≤ b + c) : 2 ^ a / 2 ^ b ≤ 2 ^ c :=
  Nat.div_le_of_le_mul (pow_add 2 b c ▸ two_pow_le h)

/-- Proves an inequality between two products of powers of two. The left side may be divided by another power. -/
macro "compare_exponents" : tactic =>
  `(tactic| (
    try simp only [← pow_add]
    first | (with_reducible refine two_pow_div_le ?_) | refine two_pow_le ?_
    omega))

/-! ## Exponentially small errors -/

theorem smaller_error (h : b ≤ a) : (1 : ℝ) / 2 ^ a ≤ 1 / 2 ^ b :=
  one_div_pow_le_one_div_pow_of_le (by norm_num) h

theorem magnified_error (h : c + b ≤ a) : (2 : ℝ) ^ c / 2 ^ a ≤ 1 / 2 ^ b := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

/-- Summing over some bits costs as many bits of accuracy. -/
theorem error_of_sum {γ : Type} [Strings γ] {_ : Fintype γ} {x y : γ → ℝ} (close : ∀ i, |x i - y i| ≤ 1 / 2 ^ a)
    (room : len γ + b ≤ a) : |∑ i, x i - ∑ i, y i| ≤ 1 / 2 ^ b := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => close i).trans ?_)
  rw [sum_const, card_univ, card_strings, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  exact magnified_error room

/-- Multiplying by a number of `c` binary digits costs `c` bits of accuracy. -/
theorem HasHeight.error_of_mul {factor x y : ℝ} (height : HasHeight c factor) (close : |x - y| ≤ 1 / 2 ^ a)
    (room : c + b ≤ a) : |factor * x - factor * y| ≤ 1 / 2 ^ b := by
  rw [← mul_sub, abs_mul]
  refine (mul_le_mul height.2 close (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_one_div]
  exact magnified_error room

end Superlinear
