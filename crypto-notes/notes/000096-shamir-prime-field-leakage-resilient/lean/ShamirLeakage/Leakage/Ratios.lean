import ShamirLeakage.Leakage.Local

/-! # Constant and slowly vanishing ratios (Corollary 8.3) -/

namespace ShamirLeakage

open Real

/-- **Corollary 8.3(a, b).** -/
theorem constant_ratio : ConstantRatio := by
  obtain ⟨a, resilient⟩ := local_leakage
  refine ⟨10 * a + 2, fun α n t θ k m hα le dealer ratio hm p _ z hz => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hk : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) ratio
  have inverse : 1 ≤ α⁻¹ := (one_le_inv₀ hα).2 (by nlinarith [(Nat.cast_le (α := ℝ)).2 (by omega : k ≤ n)])
  have ratio : n ≤ α⁻¹ * k := (le_inv_mul_iff₀ hα).2 ratio
  set d := ⌈9 * α⁻¹⌉₊
  have lower : 9 * α⁻¹ ≤ d := Nat.le_ceil _
  have upper : d < 9 * α⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have logs : logb 2 n ≤ α⁻¹ + logb 2 k := by
    have := logb_two_le_logb_two hn ratio
    rw [logb_mul (by positivity) hk.ne'] at this
    linarith [logb_two_le_self (x := α⁻¹) (by positivity)]
  have large {X : ℝ} (one : 1 ≤ X) (h : X * 2 ^ (((10 * a + 2 : ℕ) : ℝ) / α) ≤ logb 2 n) :
      X * 2 ^ (a * d) ≤ logb 2 k := by
    have power : 2 ^ (a * d) * (2 * α⁻¹) ≤ (2 : ℝ) ^ (((10 * a + 2 : ℕ) : ℝ) / α) :=
      calc _ ≤ (2 : ℝ) ^ (a * d) * 2 ^ (2 * α⁻¹) :=
            mul_le_mul_of_nonneg_left (le_rpow_of_logb_le one_lt_two (logb_two_le_self (by positivity))) (by positivity)
        _ ≤ _ := by
          rw [← rpow_natCast, ← rpow_add two_pos, div_eq_mul_inv]
          refine rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast
          nlinarith only [upper, inverse, a.cast_nonneg (α := ℝ)]
    have := mul_le_mul_of_nonneg_left power (zero_le_one.trans one)
    have big : 1 ≤ X * 2 ^ (a * d) := one_le_mul_of_one_le_of_one_le one (one_le_pow₀ one_le_two)
    linarith [mul_nonneg (sub_nonneg.2 big) (sub_nonneg.2 inverse)]
  obtain ⟨log, base⟩ := resilient n t θ k d m le dealer (Nat.cast_pos.1 hk)
    (by exact_mod_cast (by nlinarith only [lower, ratio, hk] : (9 * n : ℝ) ≤ d * k)) hm p z hz
  exact ⟨fun h => log (large (Nat.one_le_cast.2 hm) h),
    fun γ hγ hγ' h => base γ hγ hγ' (large ((one_le_div hγ).2 (hγ'.trans (Nat.one_le_cast.2 hm))) h)⟩

/-- **Corollary 8.3(c).** -/
theorem vanishing_ratio : VanishingRatio := by
  obtain ⟨a, resilient⟩ := local_leakage
  refine ⟨20 * a + 2, fun n t θ k m four le dealer ratio hm bits p _ z hz => ?_⟩
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast four
  have log_ge : (2 : ℕ) ≤ logb 2 n := (le_logb_iff_pow_le one_lt_two (by linarith)).2 (by linarith)
  rw [Nat.cast_ofNat] at log_ge
  have loglog_pos : 0 < logb 2 (logb 2 n) := logb_pos one_lt_two (by linarith)
  have hk : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) ratio
  have pos : 0 < k := Nat.cast_pos.1 hk
  rw [div_le_iff₀ loglog_pos] at ratio
  push_cast at ratio
  obtain ⟨d, steps, upper⟩ : ∃ d, 9 * n ≤ d * k ∧ d * k ≤ 10 * n :=
    ⟨9 * n / k + 1, by linarith [Nat.lt_mul_div_succ (9 * n) pos], by linarith [Nat.div_mul_le_self (9 * n) k]⟩
  refine (resilient n t θ k d m le dealer pos steps hm p z hz).1 ?_
  have power : (2 : ℝ) ^ (a * d) ≤ √(logb 2 n) := by
    rw [← le_logb_iff_pow_le one_lt_two (sqrt_pos.2 (by linarith)), logb_sqrt (by linarith), Nat.cast_mul]
    have upper : (d * k : ℝ) ≤ 10 * n := by exact_mod_cast upper
    exact le_of_mul_le_mul_left (by nlinarith only [upper, ratio, hn, a.cast_nonneg (α := ℝ)]) hk
  have root : √n ≤ k := by
    have : logb 2 (logb 2 n) ≤ 2 * √n := by
      linarith [logb_two_le_self (x := logb 2 n) (by linarith), logb_two_le_two_mul_log (x := n) (by linarith),
        log_le_sqrt n.cast_nonneg]
    refine le_of_mul_le_mul_right ?_ (sqrt_pos.2 (by linarith : (0 : ℝ) < n))
    rw [mul_self_sqrt n.cast_nonneg]
    linarith [mul_le_mul_of_nonneg_left this hk.le, (by positivity : (0 : ℝ) ≤ a * n)]
  calc (m * 2 ^ (a * d) : ℝ) ≤ √(logb 2 n) / 2 * √(logb 2 n) := by gcongr
    _ = logb 2 √n := by rw [div_mul_eq_mul_div, mul_self_sqrt (by linarith), logb_sqrt n.cast_nonneg]
    _ ≤ _ := logb_two_le_logb_two (sqrt_pos.2 (by linarith)) root

end ShamirLeakage
