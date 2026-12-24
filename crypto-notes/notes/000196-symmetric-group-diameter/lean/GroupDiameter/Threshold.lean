import GroupDiameter.Statements
import Shared.LinearAlgebra.GrowthTactic

/-! # Arithmetic of the threshold

Consequences of condition (1). Nothing here is about permutations. -/

noncomputable section

open Filter Real

namespace GroupDiameter

variable {n t : ℕ}

/-- The paper's `u`. A doubling gains a constant fraction of this many points. -/
def gain (n t : ℕ) : ℝ := t * log t / log n

theorem gain_div (c : ℝ) : gain n t / c = t * log t / (c * log n) := by rw [gain, div_div, mul_comm c]

namespace PastThreshold

variable (h : PastThreshold n t)
include h

theorem t_pos : (0 : ℝ) < t := by exact_mod_cast two_pos.trans_le h.two_le

theorem n_pos : (0 : ℝ) < n := h.t_pos.trans_le (by exact_mod_cast h.le)

theorem log_le : log t ≤ log n := log_le_log h.t_pos (by exact_mod_cast h.le)

theorem log_n_pos : 0 < log n := (log_pos (by exact_mod_cast h.two_le)).trans_le h.log_le

/-! ## The inequalities (10) -/

theorem gain_le : gain n t ≤ t := (div_le_iff₀ h.log_n_pos).2 (mul_le_mul_of_nonneg_left h.log_le t.cast_nonneg)

theorem log_le_gain : 10 ^ 6 * log n ≤ gain n t := (le_div_iff₀ h.log_n_pos).2 (by linarith [h.log_sq_le])

theorem one_le_log_t : 1 ≤ log t := by
  have : log 2 ≤ log t := log_le_log two_pos (by exact_mod_cast h.two_le)
  rw [le_log_iff_exp_le h.t_pos]
  linarith [h.gain_le, h.log_le_gain, h.log_le, log_two_gt_d9, exp_one_lt_d9]

theorem one_le_log_n : 1 ≤ log n := h.one_le_log_t.trans h.log_le

theorem gain_large : 10 ^ 6 ≤ gain n t := by linarith [h.log_le_gain, h.one_le_log_n]

theorem sqrt_le_gain : 1000 * √t ≤ gain n t := by
  have : t * log t = log n * gain n t := (mul_div_cancel₀ _ h.log_n_pos.ne').symm
  have nonneg : 0 ≤ gain n t := by linarith [h.gain_large]
  refine le_of_pow_le_pow_left₀ two_ne_zero nonneg ?_
  rw [mul_pow, sq_sqrt t.cast_nonneg]
  linarith [mul_le_mul_of_nonneg_right h.log_le_gain nonneg, mul_le_mul_of_nonneg_left h.one_le_log_t t.cast_nonneg]

/-! ## The number of points after a doubling -/

theorem afterDoubling_le : afterDoubling n t ≤ t + gain n t / 40 := by
  rw [afterDoubling, ← gain_div]
  exact Nat.floor_le (by linarith [h.gain_large, h.t_pos])

theorem le_afterDoubling : t + gain n t / 41 ≤ afterDoubling n t := by
  rw [afterDoubling, ← gain_div]
  linarith [Nat.lt_floor_add_one (t + gain n t / 40), h.gain_large]

theorem lt_afterDoubling : t < afterDoubling n t := by
  exact_mod_cast (by linarith [h.le_afterDoubling, h.gain_large] : (t : ℝ) < afterDoubling n t)

theorem afterDoubling_small : 2 * afterDoubling n t ≤ 3 * t := by
  exact_mod_cast (by linarith [h.afterDoubling_le, h.gain_le, h.t_pos] : (2 * afterDoubling n t : ℝ) ≤ 3 * t)

theorem mono {t' : ℕ} (ht : t ≤ t') (hn : t' ≤ n) : PastThreshold n t' :=
  have t_pos := h.t_pos
  ⟨h.two_le.trans ht, hn, h.log_sq_le.trans (by gcongr)⟩

/-- Each doubling raises `log log t` by `1 / (43 log n)`. -/
theorem log_log_afterDoubling : log (log t) + 1 / (43 * log n) ≤ log (log (afterDoubling n t)) := by
  -- Twice we use `log (1 + v) ≥ v / (1 + v)`, with `v = r / c`.
  have take_log {x y r c : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 0 < c) (hy : x * (1 + r / c) ≤ y) :
      log x + r / (c + 1) ≤ log y := by
    have pos : 0 < 1 + r / c := by positivity
    have : r / (c + 1) ≤ log (1 + r / c) :=
      calc r / (c + 1) ≤ r / (c + r) := div_le_div_of_nonneg_left hr (by linarith) (by linarith)
        _ = 1 - (1 + r / c)⁻¹ := by field_simp; ring
        _ ≤ log (1 + r / c) := one_sub_inv_le_log_of_pos pos
    linarith [log_le_log (mul_pos hx pos) hy, log_mul hx.ne' pos.ne']
  have log_n_pos := h.log_n_pos
  have log_t_pos : 0 < log t := zero_lt_one.trans_le h.one_le_log_t
  have once := take_log (y := afterDoubling n t) (r := log t / log n) (c := 41) h.t_pos (by positivity)
    ((div_le_one log_n_pos).2 h.log_le) (by norm_num) (le_of_eq_of_le (by rw [gain]; ring) h.le_afterDoubling)
  have twice := take_log (r := 1 / log n) (c := 42) log_t_pos (by positivity)
    ((div_le_one log_n_pos).2 h.one_le_log_n) (by norm_num) (le_of_eq_of_le (by ring) once)
  exact le_of_eq_of_le (by field_simp; ring) twice

end PastThreshold

/-- For large `n`, the threshold has order `log² n / log log n`. -/
theorem threshold_order : ThresholdOrder := by
  have large : ∀ᶠ n : ℕ in atTop, 2 ≤ log n ∧ 1 ≤ log (log n) ∧ log n ≤ log n ^ 2 / log (log n) := by growth
  filter_upwards [large] with n ⟨log_large, log_log_large, order_large⟩ t ht
  have cancel : log n ^ 2 / log (log n) * log (log n) = log n ^ 2 := div_mul_cancel₀ _ (by linarith)
  refine ⟨fun h => ?_, fun h => ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ t), ht, ?_⟩⟩
  · by_contra! small
    have : log t ≤ log (log n ^ 2) := log_le_log h.t_pos (small.le.trans (div_le_self (sq_nonneg _) log_log_large))
    rw [log_pow] at this
    have := mul_le_mul small.le this (zero_le_one.trans h.one_le_log_t) (by linarith)
    push_cast at this
    linarith [h.log_sq_le, pow_pos h.log_n_pos 2]
  · have : log (log n) ≤ log t := log_le_log (by linarith) (by linarith)
    linarith [mul_le_mul h this (by linarith) t.cast_nonneg]

end GroupDiameter
