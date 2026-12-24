import KRW.Definitions
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Positivity

/-! # Logarithms of natural numbers, and their growth against powers -/

namespace KRW

open Filter Real

variable {m n : ℕ} {d : ℝ}

@[simp] theorem lg_zero : lg 0 = 0 := by simp [lg]
@[simp] theorem lg_one : lg 1 = 0 := by simp [lg]
@[simp] theorem lg_two : lg 2 = 1 := by simp [lg]
theorem lg_nonneg (n : ℕ) : 0 ≤ lg n := logb_two_natCast_nonneg n
@[gcongr] theorem lg_mono (h : m ≤ n) : lg m ≤ lg n := logb_natCast_le_logb_natCast one_le_two h
theorem one_le_lg (h : 2 ≤ n) : 1 ≤ lg n := lg_two ▸ lg_mono h
theorem lg_pow (n k : ℕ) : lg (n ^ k) = k * lg n := by simp [lg, logb_pow]
@[simp] theorem lg_two_pow (k : ℕ) : lg (2 ^ k) = k := by simp [lg_pow]

positivity_lemma lg_nonneg

theorem lg_mul (hm : m ≠ 0) (hn : n ≠ 0) : lg (m * n) = lg m + lg n := by
  simpa [lg] using logb_mul (b := 2) (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hn)

theorem lg_mul_le (m n : ℕ) : lg (m * n) ≤ lg m + lg n := by
  by_cases h : m * n = 0
  · rw [h, lg_zero]
    exact add_nonneg (lg_nonneg m) (lg_nonneg n)
  · exact (lg_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).le

theorem lg_add_le (hm : lg m ≤ d) (hn : lg n ≤ d) : lg (m + n) ≤ d + 1 := by
  rcases le_total m n with h | h
  · linarith [lg_mono (show m + n ≤ n * 2 by omega), lg_mul_le n 2, lg_two]
  · linarith [lg_mono (show m + n ≤ m * 2 by omega), lg_mul_le m 2, lg_two]

theorem lg_le_of_le_pow {k : ℕ} (h : m ≤ n ^ k) : lg m ≤ k * lg n := lg_pow n k ▸ lg_mono h

theorem lg_le_iff (hd : 0 ≤ d) : lg n ≤ d ↔ (n : ℝ) ≤ 2 ^ d := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [hd] using rpow_nonneg zero_le_two d
  · exact logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 hn)

theorem lg_le_natCast_iff {k : ℕ} : lg n ≤ k ↔ n ≤ 2 ^ k := by
  rw [lg_le_iff k.cast_nonneg, rpow_natCast]
  exact_mod_cast Iff.rfl

theorem le_two_pow_ceil (h : lg n ≤ d) : n ≤ 2 ^ ⌈d⌉₊ := lg_le_natCast_iff.1 (h.trans (Nat.le_ceil d))

/-- `m^θ logʲ m = o(m^e)` when `θ < e`. -/
theorem eventually_rpow_mul_lg_le {θ e ε : ℝ} (h : θ < e) (hε : 0 < ε) (C : ℝ) (j : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * ((m : ℝ) ^ θ * lg m ^ j) ≤ ε * (m : ℝ) ^ e := by
  unfold lg
  growth

/-- `m^θ = o(m^e)` when `θ < e`. -/
theorem eventually_rpow_le {θ e ε : ℝ} (h : θ < e) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ θ ≤ ε * (m : ℝ) ^ e := by
  simpa only [pow_zero, mul_one] using eventually_rpow_mul_lg_le h hε C 0

/-- `log m = o(m^e)`. -/
theorem eventually_lg_le_rpow {e ε : ℝ} (h : 0 < e) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C * lg m ≤ ε * (m : ℝ) ^ e := by
  simpa only [rpow_zero, pow_one, one_mul] using eventually_rpow_mul_lg_le h hε C 1

/-- `log m = o(m)`. -/
theorem eventually_lg_le {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ m : ℕ in atTop, C * lg m ≤ ε * m := by
  simpa only [rpow_one] using eventually_lg_le_rpow one_pos hε C

theorem eventually_le_lg (C : ℝ) : ∀ᶠ m : ℕ in atTop, C ≤ lg m :=
  ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

theorem eventually_const_le {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ m : ℕ in atTop, C ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop C

/-- For `0 < θ < 1`, the number `u = ⌈m^θ⌉` is above `log m`, and `u log m = o(m)`. So the depth of all matrix arithmetic in
dimension `2^O(u)` is negligible against `m`. -/
theorem eventually_negligible {θ ε : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ lg m ≤ ⌈(m : ℝ) ^ θ⌉₊ ∧ C * (lg m * ⌈(m : ℝ) ^ θ⌉₊) ≤ ε * m := by
  filter_upwards [eventually_ge_atTop 2, eventually_lg_le_rpow h0 one_pos 1, eventually_rpow_mul_lg_le h1 hε (2 * |C|) 1]
    with m hm hlg h
  rw [rpow_one, pow_one] at h
  have one := one_le_lg hm
  have ceil : (⌈(m : ℝ) ^ θ⌉₊ : ℝ) ≤ 2 * (m : ℝ) ^ θ := by linarith [Nat.ceil_lt_add_one (rpow_nonneg m.cast_nonneg θ)]
  refine ⟨hm, by linarith [Nat.le_ceil ((m : ℝ) ^ θ)], ?_⟩
  calc C * (lg m * ⌈(m : ℝ) ^ θ⌉₊) ≤ |C| * (lg m * (2 * (m : ℝ) ^ θ)) := by gcongr; exact le_abs_self C
    _ ≤ ε * m := by linarith

end KRW
