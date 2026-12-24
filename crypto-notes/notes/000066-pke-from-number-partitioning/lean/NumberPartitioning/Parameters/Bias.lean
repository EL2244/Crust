import NumberPartitioning.Scheme.Basic

/-!
# How much bias survives (inequality 4.1)

The bias is `γ = cos (π / (2k + 2)) ^ w`. Each factor costs about `π² / (8 k²)` in the natural logarithm, and there are about
`4 m / log m` factors. So `log (1 / γ²)` is about `π² / ln 2 = 14.23…` times `m / (k² log m)`.
-/

noncomputable section
namespace NumberPartitioning
open Real

variable {m k ℓ : ℕ}

/-- For a small angle, `-ln cos t` is very nearly `t² / 2`. -/
theorem neg_log_cos_mem {t : ℝ} (small : |t| ≤ 1 / 80) : -log (cos t) ∈ Set.Icc (0.4999 * t ^ 2) (0.5001 * t ^ 2) := by
  have square : t ^ 2 ≤ (1 / 80) ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) small 2
  have fourth : |t| ^ 4 ≤ (1 / 80) ^ 2 * t ^ 2 := by
    rw [show |t| ^ 4 = t ^ 2 * t ^ 2 by rw [← sq_abs t]; ring]
    exact mul_le_mul_of_nonneg_right square (sq_nonneg t)
  obtain ⟨above, below⟩ := abs_le.1 (cos_bound (small.trans (by norm_num)))
  have nonneg := sq_nonneg t
  have near_one : 0.9999 ≤ cos t := by linarith
  have pos : 0 < cos t := by linarith
  refine ⟨by linarith [log_le_sub_one_of_pos pos], ?_⟩
  calc -log (cos t) ≤ (cos t)⁻¹ - 1 := log_inv (cos t) ▸ log_le_sub_one_of_pos (inv_pos.2 pos)
    _ = (1 - cos t) / cos t := by field_simp
    _ ≤ (1 - cos t) / 0.9999 := div_le_div_of_nonneg_left (sub_nonneg.2 (cos_le_one t)) (by norm_num) near_one
    _ ≤ 0.5001 * t ^ 2 := (div_le_iff₀ (by norm_num)).2 (by linarith)

/-- The cost of one factor of the bias, times `k²`. -/
theorem cost_of_one_summand (hk : 128 ≤ k) : -log (cos (π / (2 * k + 2))) * k ^ 2 ∈ Set.Icc 1.214 1.2341 := by
  have hk : (128 : ℝ) ≤ k := by exact_mod_cast hk
  have pos : 0 < π / (2 * k + 2) := by positivity
  have angle : π / (2 * k + 2) * (2 * k + 2) = π := div_mul_cancel₀ _ (by positivity)
  generalize π / (2 * k + 2) = t at pos angle
  have many := mul_le_mul_of_nonneg_left hk pos.le
  have lower : 1.5585 ^ 2 ≤ (t * k) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d4]) 2
  have upper : (t * k) ^ 2 ≤ 1.5708 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d4]) 2
  obtain ⟨above, below⟩ := neg_log_cos_mem (t := t) (by rw [abs_of_pos pos]; linarith [pi_lt_d4])
  exact ⟨by linarith [mul_le_mul_of_nonneg_right above (sq_nonneg (k : ℝ))],
    by linarith [mul_le_mul_of_nonneg_right below (sq_nonneg (k : ℝ))]⟩

/-- The number of factors, times `log m / m`. -/
theorem number_of_summands (hm : 1000 ≤ m) : summands m * logb 2 m / m ∈ Set.Icc 4 4.012 := by
  have hm : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have pos : 0 < logb 2 m := logb_pos one_lt_two (by linarith)
  have short : logb 2 m ≤ 0.012 * m := by
    have linear := logb_two_le_self (x := m / 2 ^ 10) (by positivity)
    rw [logb_div (by linarith) (by norm_num), logb_two_two_pow] at linear
    push_cast at linear
    linarith
  have lower : 4 * m ≤ summands m * logb 2 m := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have upper : (summands m - 1) * logb 2 m < 4 * m :=
    (lt_div_iff₀ pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg (by linarith) pos.le)))
  exact ⟨(le_div_iff₀ (by linarith)).2 lower, (div_le_iff₀ (by linarith)).2 (by linarith)⟩

/-- **Inequality (4.1).** -/
theorem logb_inv_bias_sq_mem (hm : 1000 ≤ m) (hk : 128 ≤ k) :
    logb 2 (1 / bias m k ^ 2) ∈ Set.Icc (14 * (m / (k ^ 2 * logb 2 m))) (14.3 * (m / (k ^ 2 * logb 2 m))) := by
  have one_lt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have k_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have log_pos := logb_pos one_lt_two one_lt
  have two_pos := Real.log_pos one_lt_two
  have split : logb 2 (1 / bias m k ^ 2) =
      2 * (summands m * logb 2 m / m * (-log (cos (π / (2 * k + 2))) * k ^ 2)) / log 2 * (m / (k ^ 2 * logb 2 m)) := by
    generalize logb 2 m = L at log_pos
    rw [logb, bias, one_div, log_inv, log_pow, log_pow]
    generalize log (cos (π / (2 * k + 2))) = c
    push_cast
    field_simp
  obtain ⟨few, many⟩ := number_of_summands hm
  obtain ⟨cheap, dear⟩ := cost_of_one_summand hk
  have lower := mul_le_mul few cheap (by norm_num) (by linarith)
  have upper := mul_le_mul many dear (by linarith) (by norm_num)
  have scale : 0 ≤ m / (k ^ 2 * logb 2 m) := div_nonneg m.cast_nonneg (mul_nonneg (sq_nonneg _) log_pos.le)
  rw [split]
  exact ⟨mul_le_mul_of_nonneg_right ((le_div_iff₀ two_pos).2 (by linarith [log_two_lt_d9])) scale,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ two_pos).2 (by linarith [log_two_gt_d9])) scale⟩

/-- Narrower noise leaves more bias. -/
theorem bias_mono {k' : ℕ} (hk : 0 < k) (le : k ≤ k') : bias m k ≤ bias m k' := by
  have le : (k : ℝ) ≤ k' := by exact_mod_cast le
  exact pow_le_pow_left₀ (cos_pi_div_pos hk).le (cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (div_le_self pi_pos.le (by linarith [k.cast_nonneg (α := ℝ)]))
    (div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith))) _

/-- **The race.** If `k` is as large as it can be with `m ^ k ≤ 2 ^ ℓ`, up to a factor of two, then the parties need
`m ^ Θ(m / ℓ²)` copies. -/
theorem inv_bias_sq_mem (hm : 1000 ≤ m) (long : m ^ 256 ≤ 2 ^ ℓ) (le : m ^ k ≤ 2 ^ ℓ) (lt : 2 ^ ℓ < m ^ (2 * k)) :
    1 / bias m k ^ 2 ∈ Set.Icc ((m : ℝ) ^ (14 * (m / ℓ ^ 2) : ℝ)) (m ^ (57.2 * (m / ℓ ^ 2) : ℝ)) := by
  have hk : 256 < 2 * k := (Nat.pow_lt_pow_iff_right (by omega)).1 (long.trans_lt lt)
  have one_lt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have m_pos : (0 : ℝ) < m := one_pos.trans one_lt
  have k_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have log_pos := logb_pos one_lt_two one_lt
  have below := logb_natCast_le_logb_natCast one_le_two le
  have above := logb_natCast_le_logb_natCast one_le_two lt.le
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow, logb_pow] at below above
  obtain ⟨lower, upper⟩ := logb_inv_bias_sq_mem hm (by omega : 128 ≤ k)
  have pos : 0 < 1 / bias m k ^ 2 := one_div_pos.2 (pow_pos (bias_pos (by omega)) 2)
  rw [Set.mem_Icc, ← logb_le_logb one_lt_two (rpow_pos_of_pos m_pos _) pos,
    ← logb_le_logb one_lt_two pos (rpow_pos_of_pos m_pos _)]
  simp only [logb_rpow_eq_mul_logb_of_pos m_pos]
  generalize logb 2 m = L at *
  have ℓ_pos : (0 : ℝ) < ℓ := (mul_pos k_pos log_pos).trans_le below
  constructor
  · calc _ = 14 * (m * L) / ℓ ^ 2 := by ring
      _ ≤ 14 * (m * L) / (k * L) ^ 2 := by gcongr
      _ = 14 * (m / (k ^ 2 * L)) := by field_simp
      _ ≤ _ := lower
  · calc _ ≤ 14.3 * (m / (k ^ 2 * L)) := upper
      _ = 57.2 * (m * L) / ((2 * k : ℕ) * L) ^ 2 := by push_cast; field_simp; norm_num
      _ ≤ 57.2 * (m * L) / ℓ ^ 2 := by gcongr
      _ = _ := by ring

end NumberPartitioning
