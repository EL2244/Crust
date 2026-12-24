import Mathlib

/-!
# A bounded polynomial cannot be steep

Markov's bound on the slope of a polynomial, in a dual form and with `H³` in place of `H²`.
-/

noncomputable section
namespace UnconditionalEncryption
open Finset

namespace Slope
variable (H : ℕ)

/-- The points `ρⱼ`, for `0 ≤ j ≤ 2H`. -/
def point (j : ℕ) : ℝ := ((j - H) / (2 * H)) ^ 2

/-- The paper's `hⱼ`. -/
def coefficient (j : ℕ) : ℝ := (2 * H).choose j * (-1) ^ j

/-- The weights `ωⱼ`, for `j ≠ H`. -/
def weight (j : ℕ) : ℝ := -(coefficient H j / coefficient H H) / point H j

theorem abs_coefficient (j : ℕ) : |coefficient H j| = (2 * H).choose j := by simp [coefficient, abs_mul, abs_pow]

theorem abs_coefficient_pos : 0 < |coefficient H H| := by
  rw [abs_coefficient]
  exact Nat.cast_pos.2 (Nat.choose_pos (by omega))

/-- Differences of order `2H` annihilate a polynomial of lower degree. -/
theorem sum_coefficient_mul_pow {d : ℕ} (low : d < H) : ∑ j ∈ range (2 * H + 1), coefficient H j * point H j ^ d = 0 := by
  have difference := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) (show 2 * d < 2 * H by omega)) (-H)
  rw [fwdDiff_iter_eq_sum_shift] at difference
  simp only [point, ← pow_mul, div_pow, ← mul_div_assoc, ← sum_div]
  refine div_eq_zero_iff.2 (.inl ((sum_congr rfl fun j mem => ?_).trans difference))
  have sign : (-1 : ℝ) ^ (2 * H - j) = (-1) ^ j := neg_one_pow_congr (by grind)
  simp [coefficient, sign, neg_add_eq_sub, mul_comm ((-1 : ℝ) ^ j)]

variable {H} {j : ℕ}

theorem point_le_one (pos : 0 < H) (le : j ≤ 2 * H) : point H j ≤ 1 := by
  have pos' : (0 : ℝ) < H := Nat.cast_pos.2 pos
  have le' : (j : ℝ) ≤ 2 * H := by exact_mod_cast le
  rw [point, div_pow, div_le_one (by positivity)]
  exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by linarith)

theorem le_point (ne : j ≠ H) : 1 / (2 * H : ℝ) ^ 2 ≤ point H j := by
  have far : (1 : ℝ) ≤ (j - H) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have : (j : ℝ) + 1 ≤ H := by exact_mod_cast lt
      nlinarith
    · have : (H : ℝ) + 1 ≤ j := by exact_mod_cast lt
      nlinarith
  rw [point, div_pow]
  gcongr

theorem point_pos (pos : 0 < H) (ne : j ≠ H) : 0 < point H j := lt_of_lt_of_le (by positivity) (le_point ne)

theorem abs_weight_le (pos : 0 < H) (ne : j ≠ H) : |weight H j| ≤ (2 * H) ^ 2 := by
  have middle : |coefficient H j / coefficient H H| ≤ 1 := by
    rw [abs_div, div_le_one (abs_coefficient_pos H), abs_coefficient, abs_coefficient, Nat.cast_le]
    simpa using Nat.choose_le_middle j (2 * H)
  rw [weight, abs_div, abs_neg, abs_of_pos (point_pos pos ne), div_le_iff₀ (point_pos pos ne)]
  exact middle.trans ((div_le_iff₀' (by positivity)).1 (le_point ne))

theorem sum_weight_mul_pow {d : ℕ} (low : d < H) :
    ∑ j ∈ (range (2 * H + 1)).erase H, weight H j * point H j ^ (d + 1) = 0 ^ d := by
  have nonzero : coefficient H H ≠ 0 := abs_pos.1 (abs_coefficient_pos H)
  calc ∑ j ∈ (range (2 * H + 1)).erase H, weight H j * point H j ^ (d + 1)
      = -(coefficient H H)⁻¹ * ∑ j ∈ (range (2 * H + 1)).erase H, coefficient H j * point H j ^ d := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [weight, pow_succ', ← mul_assoc, div_mul_cancel₀ _ (point_pos (by omega) (ne_of_mem_erase hj)).ne']
        ring
    _ = point H H ^ d := by
        rw [sum_erase_eq_sub (mem_range.2 (by omega)), sum_coefficient_mul_pow H low, zero_sub, neg_mul_neg,
          inv_mul_cancel_left₀ nonzero]
    _ = 0 ^ d := by simp [point]

end Slope

/-- **Lemma 12.2.** The slope at 0 of a polynomial of degree at most `H` without constant term is a combination of its values
at points `ρⱼ` of `[0, 1]`, with weights `ωⱼ` of total size at most `12 H³`. -/
theorem exists_slope_formula {H : ℕ} (pos : 0 < H) :
    ∃ (s : Finset ℕ) (ω ρ : ℕ → ℝ), (∀ j ∈ s, 0 ≤ ρ j ∧ ρ j ≤ 1) ∧ ∑ j ∈ s, |ω j| ≤ 12 * H ^ 3 ∧
      ∀ d, 1 ≤ d → d ≤ H → ∑ j ∈ s, ω j * ρ j ^ d = if d = 1 then 1 else 0 := by
  refine ⟨(range (2 * H + 1)).erase H, Slope.weight H, Slope.point H, fun j hj => ?_, ?_, fun d one_le le => ?_⟩
  · exact ⟨sq_nonneg _, Slope.point_le_one pos (Nat.le_of_lt_succ (mem_range.1 (mem_of_mem_erase hj)))⟩
  · refine (sum_le_sum fun j hj => Slope.abs_weight_le pos (ne_of_mem_erase hj)).trans ?_
    rw [sum_const, card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel, nsmul_eq_mul]
    calc ((2 * H : ℕ) : ℝ) * (2 * H : ℝ) ^ 2 = 8 * (H : ℝ) ^ 3 := by push_cast; ring
      _ ≤ 12 * (H : ℝ) ^ 3 := by gcongr; norm_num
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' one_le
    rw [Slope.sum_weight_mul_pow le, zero_pow_eq]
    simp

end UnconditionalEncryption
