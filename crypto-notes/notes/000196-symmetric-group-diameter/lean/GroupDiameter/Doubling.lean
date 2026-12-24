import GroupDiameter.AddingEntries
import GroupDiameter.Background.Binomials
import GroupDiameter.Levels
import GroupDiameter.Threshold

/-! # The doubling theorem (Section 6)

We add `j` entries to the tuples by Proposition 5.1, and then give half of them back. The low levels are small because
the walk already mixes `t` points. The high levels are small because few of their copies survive the shortening.

We bound the low levels one by one, where the paper sums a geometric series. -/

open Equiv Finset Real

namespace GroupDiameter

variable {n j k t t' : ℕ} {μ₁ μ₂ ν : Law (Perm (Fin n))}

/-- **Low levels.** Slightly longer tuples do not have enough extra copies of level `k` to offset the squaring. -/
theorem low_level (hν : PositiveDefinite ν) (ht : 2 * t ≤ n) (mixes : fixedTuples t ν ≤ 2) (ht' : 2 * t' ≤ 3 * t)
    (hk : 1 ≤ k) (low : 4 * k ≤ t) : t'.choose k * levelTrace k (ν ^ 2) ≤ 2 / t * (t.choose k * levelTrace k ν) := by
  have t_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have copies : (t'.choose k : ℝ) ≤ 2 / t * t.choose k ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' t_pos]
    exact_mod_cast mul_choose_le_choose_sq hk low ht'
  have small : t.choose k * levelTrace k ν ≤ 1 := hν.choose_mul_levelTrace_le ht mixes (mem_Icc.2 ⟨hk, by omega⟩)
  have := hν.levelTrace_nonneg k
  calc t'.choose k * levelTrace k (ν ^ 2) ≤ 2 / t * t.choose k ^ 2 * levelTrace k ν ^ 2 :=
        mul_le_mul copies (hν.levelTrace_sq_le k) ((hν.pow 2).levelTrace_nonneg k) (by positivity)
    _ = 2 / t * (t.choose k * levelTrace k ν) * (t.choose k * levelTrace k ν) := by ring
    _ ≤ 2 / t * (t.choose k * levelTrace k ν) := mul_le_of_le_one_right (by positivity) small

/-- **High levels.** A set of `t / 4` coordinates is very unlikely to avoid the `j / 2` that we give back. -/
theorem high_level (ht : 1 ≤ t) (hj : 16 * j ≤ t) (ht' : 2 * t' ≤ 2 * t + j) (high : t ≤ 4 * k) :
    t'.choose k ≤ exp (-j / 9) * (t + j).choose k := by
  obtain hk | hk := lt_or_ge (t + j) k
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity
  have hj' : (16 * j : ℝ) ≤ t := by exact_mod_cast hj
  have pos : (0 : ℝ) < t + j := by exact_mod_cast (by omega : 0 < t + j)
  have exponent : k * (t' / (t + j) - 1 : ℝ) ≤ -j / 9 := by
    rw [div_sub_one pos.ne', ← mul_div_assoc, div_le_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast ht' : (2 * t' : ℝ) ≤ 2 * t + j) k.cast_nonneg,
      mul_le_mul_of_nonneg_left (by exact_mod_cast high : (t : ℝ) ≤ 4 * k) j.cast_nonneg,
      mul_le_mul_of_nonneg_left hj' j.cast_nonneg, mul_self_nonneg (j : ℝ)]
  rw [← div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk)]
  calc (t'.choose k / (t + j).choose k : ℝ) ≤ (t' / (t + j) : ℝ) ^ k := by
        exact_mod_cast Nat.choose_div_choose_le_pow (by omega : t' ≤ t + j) k
    _ ≤ exp (t' / (t + j) - 1) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (t' / (t + j) - 1)]) k
    _ ≤ exp (-j / 9) := by rwa [← exp_nat_mul, exp_le_exp]

/-- **Giving entries back.** Shortening the tuples from `t + j` to at most `t + j / 2` shrinks the trace of the doubled
walk by a factor `exp (-j / 9)`, apart from the constant functions and the low levels. -/
theorem giving_entries_back (hν : PositiveDefinite ν) (mixes : fixedTuples t ν ≤ 2) (ht : 1 ≤ t) (hj : 16 * j ≤ t)
    (hn : 2 * (t + j) ≤ n) (ht' : 2 * t' ≤ 2 * t + j) :
    fixedTuples t' (ν ^ 2) ≤ 1 + 2 / t + exp (-j / 9) * fixedTuples (t + j) (ν ^ 2) := by
  have each (k) (hk : k ∈ Icc 1 n) : t'.choose k * levelTrace k (ν ^ 2) ≤
      2 / t * (t.choose k * levelTrace k ν) + exp (-j / 9) * ((t + j).choose k * levelTrace k (ν ^ 2)) := by
    have before := hν.levelTrace_nonneg k
    have after := (hν.pow 2).levelTrace_nonneg k
    obtain low | high := le_total (4 * k) t
    · exact le_add_of_le_of_nonneg (low_level hν (by omega) mixes (by omega) (mem_Icc.1 hk).1 low) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        ((mul_le_mul_of_nonneg_right (high_level ht hj ht' high) after).trans (mul_assoc ..).le)
  have total := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  rw [fixedTuples_eq_sum_levels (by omega)] at mixes ⊢
  rw [fixedTuples_eq_sum_levels hn]
  linarith [mul_le_mul_of_nonneg_left mixes (by positivity : (0 : ℝ) ≤ 2 / t), exp_pos (-j / 9)]

/-- This is what the threshold is for: past it, giving entries back gains more than adding them cost. -/
theorem PastThreshold.entryCost_le (h : PastThreshold n t) : 4 * n * entryCost n t ≤ exp (gain n t / 153) := by
  have t_pos := h.t_pos
  have n_pos := h.n_pos
  have root_pos : 0 < (t : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have root_sq : (t : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) = √t := by
    rw [← rpow_add t_pos, sqrt_eq_rpow]; norm_num
  have log_le_root : 1 + log t ≤ 4 * (t : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [log_le_sub_one_of_pos root_pos, log_rpow t_pos (1 / 4)]
  rw [entryCost, ← log_le_iff_le_exp (by positivity)]
  simp (disch := positivity) only [log_mul, log_rpow, log_pow, log_exp, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left log_le_root root_pos.le, h.sqrt_le_gain, h.log_le_gain, h.one_le_log_n,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- The doubling theorem for a positive definite measure. -/
theorem PositiveDefinite.doubling (hν : PositiveDefinite ν) (h : PastThreshold n t) (third : 3 * t ≤ n)
    (mixes : fixedTuples t ν ≤ 2) : fixedTuples (afterDoubling n t) (ν ^ 2) ≤ 1 + 3 / t := by
  have t_pos := h.t_pos
  have n_pos := h.n_pos
  have ht : 1 ≤ t := one_le_two.trans h.two_le
  -- The number of entries that we add is `j = ⌊u / 16⌋`.
  obtain ⟨j, j_large, j_small⟩ : ∃ j : ℕ, gain n t / 17 ≤ j ∧ j ≤ gain n t / 16 :=
    ⟨⌊gain n t / 16⌋₊, by linarith [Nat.lt_floor_add_one (gain n t / 16), h.gain_large],
      Nat.floor_le (by linarith [h.gain_large])⟩
  have hj : 1 ≤ j := by exact_mod_cast (by linarith [h.gain_large] : (1 : ℝ) ≤ j)
  have hjt : 16 * j ≤ t := by exact_mod_cast (by linarith [h.gain_le] : (16 * j : ℝ) ≤ t)
  have half : 2 * afterDoubling n t ≤ 2 * t + j := by
    exact_mod_cast (by linarith [h.afterDoubling_le, h.gain_large] : (2 * afterDoubling n t : ℝ) ≤ 2 * t + j)
  have long : fixedTuples (t + j) (ν ^ 2) ≤ exp (j / 9) / n :=
    calc fixedTuples (t + j) (ν ^ 2) ≤ entryCost n t * fixedTuples t ν ^ 2 :=
          adding_entries hν ht hj (by omega) (by rwa [← gain_div])
      _ ≤ entryCost n t * 2 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ fixedTuples_nonneg mixes 2) (by unfold entryCost; positivity)
      _ ≤ exp (j / 9) / n := by
          rw [le_div_iff₀ n_pos]
          linarith [h.entryCost_le, exp_le_exp.2 (by linarith : gain n t / 153 ≤ j / 9)]
  calc fixedTuples (afterDoubling n t) (ν ^ 2) ≤ 1 + 2 / t + exp (-j / 9) * fixedTuples (t + j) (ν ^ 2) :=
        giving_entries_back hν mixes ht hjt (by omega) half
    _ ≤ 1 + 2 / t + exp (-j / 9) * (exp (j / 9) / t) := by gcongr; exact long.trans (by gcongr; exact h.le)
    _ = 1 + 3 / t := by rw [neg_div, exp_neg]; field_simp; ring

/-- **Theorem 1.3.** -/
theorem doubling_theorem : DoublingTheorem := by
  intro n t μ₁ μ₂ h third mixes₁ mixes₂
  obtain ⟨μ, hμ, squared⟩ := collisions_mul_le_fixedTuples_sq (afterDoubling n t) μ₁ μ₂
  have mixes : Mixes μ t := by obtain rfl | rfl : μ = μ₁ ∨ μ = μ₂ := (by simpa using hμ) <;> assumption
  exact squared.trans ((positiveDefinite_symmetrize μ).doubling h third mixes.fixedTuples_le)

/-- The convolution mixes `t'` points, so the theorem can be applied again. -/
theorem Mixes.doubling (mixes₁ : Mixes μ₁ t) (mixes₂ : Mixes μ₂ t) (h : PastThreshold n t) (third : 3 * t ≤ n) :
    Mixes (μ₁ * μ₂) (afterDoubling n t) where
  le := by have := h.afterDoubling_small; omega
  collisions_le := by
    have : (3 / t : ℝ) ≤ 1 := (div_le_one h.t_pos).2 (by linarith [h.gain_le, h.gain_large])
    linarith [doubling_theorem n t μ₁ μ₂ h third mixes₁ mixes₂]

theorem doubling_mixes_more : DoublingMixesMore := fun _ _ _ _ h third mixes₁ mixes₂ =>
  ⟨mixes₁.doubling mixes₂ h third, by simpa only [gain_div] using h.le_afterDoubling⟩

end GroupDiameter
