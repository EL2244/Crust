import Vrf.Math.Leftover.Statement
/-! Jensen, Markov and Cauchy-Schwarz in `ℝ≥0∞`. -/
namespace Vrf.Leftover.Proof
open Classical Common
open scoped ENNReal NNReal
variable {A : Type}

theorem two_mul_le (a b : ℝ≥0∞) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe a =>
    induction b using ENNReal.recTopCoe with
    | top => simp
    | coe b =>
      have : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
        rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]
      exact_mod_cast this

theorem sq_mean_le (p : PMF A) (g : A → ℝ≥0∞) : mean p g ^ 2 ≤ mean p fun a => g a ^ 2 := by
  have h : 2 * mean p g ^ 2 ≤ 2 * mean p fun a => g a ^ 2 :=
    calc 2 * mean p g ^ 2 = mean p fun a => mean p fun b => 2 * (g a * g b) := by
          simp only [mean_mul, mean_mul_const, sq]
      _ ≤ mean p fun a => mean p fun b => g a ^ 2 + g b ^ 2 :=
          mean_mono _ fun a _ => mean_mono _ fun b _ => two_mul_le _ _
      _ = _ := by simp only [mean_add, mean_const, two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h

/-- Cauchy-Schwarz with the weights `ω`. -/
theorem sq_tsum_le (ω : PMF A) (D : A → ℝ≥0∞) : (∑' z, D z) ^ 2 ≤ ∑' z, D z ^ 2 / ω z := by
  by_cases h : ∃ z, ω z = 0 ∧ D z ≠ 0
  · obtain ⟨z, h0, h1⟩ := h
    refine le_top.trans (le_trans ?_ (ENNReal.le_tsum z))
    rw [h0, ENNReal.div_zero (pow_ne_zero _ h1)]
  push Not at h
  have e : ∑' z, D z = mean ω fun z => D z / ω z := tsum_congr fun z => by
    by_cases h0 : ω z = 0
    · simp [h0, h z h0]
    · rw [ENNReal.mul_div_cancel h0 (ω.apply_ne_top z)]
  rw [e]
  refine (sq_mean_le _ _).trans (ENNReal.tsum_le_tsum fun z => ?_)
  by_cases h0 : ω z = 0
  · simp [h0]
  · beta_reduce; rw [sq, sq, ← mul_assoc, ENNReal.mul_div_cancel h0 (ω.apply_ne_top z), mul_div_assoc]

theorem le_rpow_half {x c : ℝ≥0∞} (h : x ^ 2 ≤ c) : x ≤ c ^ (1 / 2 : ℝ) := by
  have := ENNReal.rpow_le_rpow h (z := 1 / 2) (by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at this

theorem le_of_sq_le_sq {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

theorem forms : Forms := fun A κ D c h => by
  have j := (sq_mean_le κ D).trans h
  refine ⟨le_rpow_half j, fun t => le_trans ?_ h, fun b hb => le_of_sq_le_sq (j.trans (hb.trans_eq (by rw [← pow_mul, mul_comm])))⟩
  rw [← mean_ind, ← mean_mul]
  refine mean_mono _ fun a _ => ?_
  by_cases e : t ≤ D a
  · rw [ind_pos e, mul_one]; gcongr
  · simp [ind_neg e]

/-- A mean square of `2 D` bounds the mean of `D`, as a real. -/
theorem mean_le_sqrt {κ : PMF A} {D : A → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : mean κ (fun a => (2 * D a) ^ 2) ≤ c) :
    mean κ D ≤ .ofReal (√c.toReal / 2) := by
  have j := (sq_mean_le κ _).trans h
  rw [mean_mul] at j
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (le_of_sq_le_sq (j.trans_eq ?_))
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ two_ne_zero,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
end Vrf.Leftover.Proof
