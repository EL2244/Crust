import Shared.LinearAlgebra.Logb

/-! # At a constant ratio, the parameter `C` can be a constant times `log n` -/

namespace ShamirLeakage.Resilience

open Filter Real

/-- With `n` parties, dimension `k` meets the hypotheses of the exact theorems for the parameters `d` and `C`, and their
bounds are below `exp (-n ^ 0.9)` with room to spare. -/
structure Ample (a d : ℕ) (C : ℝ) (n k : ℕ) : Prop where
  pos : 1 ≤ k
  steps : 9 * n ≤ d * k
  large : C * 2 ^ (a * d) ≤ logb 2 k
  negligible : (n : ℝ) ^ (0.9 : ℝ) + 3 ≤ k / (48 * 16 ^ C)

theorem Ample.large_of_le {a d n k : ℕ} {C C' : ℝ} (h : Ample a d C n k) (le : C' ≤ C) : C' * 2 ^ (a * d) ≤ logb 2 k :=
  le_trans (by gcongr) h.large

theorem eventually_le_mul_log {c : ℝ} (hc : 0 < c) (X : ℝ) : ∀ᶠ n : ℕ in atTop, X ≤ c * logb 2 n :=
  (((tendsto_logb_atTop one_lt_two).const_mul_atTop hc).eventually_ge_atTop X).natCast_atTop

theorem eventually_ample (a : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ (d : ℕ) (c : ℝ), 0 < d ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ t θ : ℕ, θ + α * n ≤ t →
      ∃ k, k + θ + 1 = t ∧ Ample a d (c * logb 2 n) n k := by
  obtain ⟨d, hd⟩ := exists_nat_gt (18 / α)
  refine ⟨d, (100 * 2 ^ (a * d))⁻¹, Nat.cast_pos.1 (lt_trans (by positivity) hd), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (y := 0.06) (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (384 / α)]
    with n hn spare t θ ratio
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have pos : (0 : ℝ) < n := by linarith
  have big : 1 ≤ (n : ℝ) ^ (0.94 : ℝ) := one_le_rpow one (by norm_num)
  have linear : 384 * (n : ℝ) ^ (0.94 : ℝ) ≤ α * n :=
    calc _ ≤ α * (n : ℝ) ^ (0.06 : ℝ) * n ^ (0.94 : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀' hα).1 spare) (by linarith)
      _ = _ := by rw [mul_assoc, ← rpow_add pos]; norm_num
  have short : θ < t := (Nat.cast_lt (α := ℝ)).1 (by linarith)
  obtain ⟨k, rfl⟩ : ∃ k, k + θ + 1 = t := ⟨t - θ - 1, by omega⟩
  push_cast at ratio
  have hk : 192 * (n : ℝ) ^ (0.94 : ℝ) ≤ k := by linarith
  have log_nonneg := logb_nonneg one_lt_two one
  refine ⟨k, rfl, (Nat.one_le_cast (α := ℝ)).1 (by linarith), ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hα] at hd
    suffices (9 * n : ℝ) ≤ d * k by exact_mod_cast this
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : α * n ≤ 2 * k) d.cast_nonneg, hd, pos]
  · have := logb_two_le_logb_two (x := (n : ℝ) ^ (0.94 : ℝ)) (y := k) (by linarith) (by linarith)
    rw [logb_rpow_eq_mul_logb_of_pos pos] at this
    calc _ = logb 2 n / 100 := by field_simp
      _ ≤ _ := by linarith
  · have sixteen : (16 : ℝ) ^ ((100 * 2 ^ (a * d))⁻¹ * logb 2 n) ≤ n ^ (0.04 : ℝ) := by
      have : (100 * 2 ^ (a * d) : ℝ)⁻¹ ≤ 100⁻¹ :=
        inv_anti₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one_le_two))
      rw [← two_rpow_mul_logb pos, show (16 : ℝ) = 2 ^ ((4 : ℕ) : ℝ) by rw [rpow_natCast]; norm_num,
        ← rpow_mul zero_le_two]
      exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [mul_le_mul_of_nonneg_right this log_nonneg])
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ 4 * (n : ℝ) ^ (0.9 : ℝ) * (48 * n ^ (0.04 : ℝ)) :=
          mul_le_mul (by linarith [one_le_rpow one (by norm_num : (0 : ℝ) ≤ 0.9)]) (by linarith) (by positivity)
            (by positivity)
      _ = 192 * (n : ℝ) ^ (0.9 + 0.04 : ℝ) := by rw [rpow_add pos]; ring
      _ ≤ _ := by rwa [show (0.9 + 0.04 : ℝ) = 0.94 by norm_num]

end ShamirLeakage.Resilience
