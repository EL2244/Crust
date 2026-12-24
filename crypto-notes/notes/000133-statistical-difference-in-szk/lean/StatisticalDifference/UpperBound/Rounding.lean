import StatisticalDifference.Constant.Combination
import StatisticalDifference.UpperBound.Interpolation
import StatisticalDifference.UpperBound.Polynomial

/-!
# The explicit combination (Section 6.3)

Take the combination of `K + 1` levels that approximates the rounded V, multiply it by `M ^ 2` for `M = 2 ^ K`, round the
weights to integers, and subtract a constant that lies between its values on the two kinds of instances. The weights of Lemma
6.2 are rational multiples of `ln 2`. We leave that factor out, so that only the constant has to know `ln 2`.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Finset

/-- The combination for the polynomial `roundedV n`, with `K = 2 ^ s` and the constant `-N₀`. -/
def explicitCombination (N₀ n s : ℕ) : Combination where
  constant := -N₀
  size := 2 ^ s + 1
  weight j := ⌊(2 ^ 2 ^ s) ^ 2 * levelWeight (roundedVCoeff n) (4 * n + 1) (2 ^ s) j⌋
  level j := ⟨j, s + 6, j.is_le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))⟩

theorem abs_sum_roundedVCoeff_le (n : ℕ) (x : ℝ) (h : |x| ≤ 1) :
    |∑ k ∈ range (4 * n + 1), roundedVCoeff n k * x ^ (2 * (k + 1))| ≤ 1 :=
  sum_roundedVCoeff n x ▸ (abs_roundedV_le n h).trans h

private theorem abs_floor_sub_le (q : ℚ) : |(⌊q⌋ - q : ℝ)| ≤ 1 := by
  rw [← Rat.floor_cast (α := ℝ)]
  exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one (q : ℝ)], by linarith [Int.floor_le (q : ℝ)]⟩

section
variable (N₀ : ℕ) {n s : ℕ} (many : 19 * (4 * n + 1) < 2 ^ s)
include many

/-- The weights, which are numbers of samples, are polynomial in `M`. -/
theorem natAbs_weight_explicitCombination_le (j : Fin (2 ^ s + 1)) :
    ((explicitCombination N₀ n s).weight j).natAbs ≤ (2 ^ 2 ^ s) ^ 12 + 1 := by
  have size := abs_levelWeight_le (abs_sum_roundedVCoeff_le n) many j
  have rounding := (abs_sub_abs_le_abs_sub ..).trans
    (abs_floor_sub_le ((2 ^ 2 ^ s) ^ 2 * levelWeight (roundedVCoeff n) (4 * n + 1) (2 ^ s) j))
  rw [show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_mul, pow_mul'] at size
  push_cast at rounding
  rw [abs_mul, abs_of_nonneg (sq_nonneg ((2 : ℝ) ^ 2 ^ s))] at rounding
  rw [← Nat.cast_le (α := ℝ), ← Int.cast_natCast, Int.natCast_natAbs]
  simp only [explicitCombination]
  push_cast
  generalize (2 : ℝ) ^ 2 ^ s = M at *
  linarith [mul_le_mul_of_nonneg_left size (sq_nonneg M)]

/-- Interpolation and rounding each cost at most `M`. -/
theorem abs_shape_explicitCombination_sub_le {M x : ℝ} (hM : M = 2 ^ 2 ^ s) (hx : |x| ≤ 1) :
    |(explicitCombination N₀ n s).shape x - (M ^ 2 * (roundedV n x / Real.log 2) - N₀)| ≤ 2 * M := by
  have M0 : 0 < M := hM ▸ by positivity
  let w := levelWeight (roundedVCoeff n) (4 * n + 1) (2 ^ s)
  let u (j : Fin (2 ^ s + 1)) : ℝ := φ (((explicitCombination N₀ n s).level j).val * x)
  have interpolation : |M ^ 2 * (∑ j, w j * u j - roundedV n x / Real.log 2)| ≤ M := by
    have level (j) : u j = φ ((j : ℕ) / (2 ^ s : ℕ) * (x / 64)) := congrArg φ <| by
      simp only [explicitCombination, NoiseLevel.val, pow_add]
      push_cast
      field_simp
      ring
    simp only [level, abs_mul, abs_of_nonneg (sq_nonneg M), ← sum_roundedVCoeff]
    refine (mul_le_mul_of_nonneg_left (abs_sum_levelWeight_mul_φ_sub_le (abs_sum_roundedVCoeff_le n) many hx)
      (sq_nonneg M)).trans ?_
    rw [← hM, mul_one_div, sq, mul_div_cancel_right₀ _ M0.ne']
  have scaled (j) : (((2 ^ 2 ^ s) ^ 2 * w j : ℚ) : ℝ) = M ^ 2 * w j := by rw [hM]; push_cast; rfl
  have rounding : |∑ j, (⌊(2 ^ 2 ^ s) ^ 2 * w j⌋ - M ^ 2 * w j) * u j| ≤ M := calc
    _ ≤ ∑ _j : Fin (2 ^ s + 1), (1 : ℝ) := (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun j _ =>
      abs_mul_le_one (scaled j ▸ abs_floor_sub_le _) (abs_φ_le_one (abs_mul_le_one (NoiseLevel.abs_val_le _) hx))
    _ ≤ M := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_one, hM]
      exact_mod_cast Nat.lt_two_pow_self
  have shape : (explicitCombination N₀ n s).shape x = (-N₀ : ℤ) + ∑ j, ⌊(2 ^ 2 ^ s) ^ 2 * w j⌋ * u j := rfl
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at rounding
  rw [shape, Int.cast_neg, Int.cast_natCast]
  rw [abs_le] at *
  exact ⟨by linarith [interpolation.1, rounding.1], by linarith [interpolation.2, rounding.2]⟩

end

/-! ## The constant -/

/-- A rational approximation to `ln 2`. -/
def approximateLog (M : ℕ) : ℚ := harmonic (2 * M) - harmonic M

/-- These bounds hold because `harmonic n - ln n` decreases and `harmonic n - ln (n + 1)` increases. -/
theorem approximateLog_bounds {M : ℕ} (pos : (0 : ℝ) < M) :
    (approximateLog M : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ approximateLog M + 1 / M := by
  have ne : M ≠ 0 := mod_cast pos.ne'
  have low := Real.strictAnti_eulerMascheroniSeq' (by omega : M < 2 * M)
  have high := Real.strictMono_eulerMascheroniSeq (by omega : M < 2 * M + 1)
  simp only [Real.eulerMascheroniSeq', Real.eulerMascheroniSeq, harmonic_succ, ite_eq_right ne, ite_eq_right (by omega : 2 * M ≠ 0),
    approximateLog] at low high ⊢
  push_cast at low high ⊢
  rw [show (2 * M + 1 + 1 : ℝ) = 2 * (M + 1) by ring] at high
  rw [Real.log_mul two_ne_zero (by positivity)] at low high
  exact ⟨by linarith, by linarith [inv_anti₀ pos (by linarith : (M : ℝ) ≤ 2 * M + 1), one_div (M : ℝ)]⟩

/-- The constant that is subtracted: a little more than the largest value on a pair at distance `β`. -/
def offset (β : ℚ) (M : ℕ) : ℕ := ⌈M ^ 2 * (β / approximateLog M)⌉.toNat + 2 * M + 1

theorem offset_bounds {β : ℚ} {M : ℕ} (β0 : (0 : ℝ) ≤ β) (β1 : (β : ℝ) ≤ 1) (large : (10 : ℝ) ≤ M) :
    M ^ 2 * (β / Real.log 2) + 2 * M + 1 ≤ offset β M ∧ offset β M ≤ M ^ 2 * (β / Real.log 2) + 6 * M + 2 := by
  have M0 : (0 : ℝ) < M := by linarith
  have log : 0.6 ≤ Real.log 2 := by numerical
  obtain ⟨low, high⟩ := approximateLog_bounds M0
  have half : (1 / 2 : ℝ) ≤ approximateLog M := by linarith [one_div_le_one_div_of_le (by norm_num) large]
  rw [offset, ← Rat.ceil_cast (α := ℝ), Int.ceil_toNat]
  push_cast
  generalize (approximateLog M : ℝ) = ℓ at *
  have ℓ0 : 0 < ℓ := by linarith
  have above : β / Real.log 2 ≤ β / ℓ := div_le_div_of_nonneg_left β0 ℓ0 low
  have near : β / ℓ - β / Real.log 2 ≤ 1 / M / (1 / 2 * (1 / 2)) := by
    rw [div_sub_div _ _ ℓ0.ne' Real.log_two_pos.ne']
    exact div_le_div₀ (by positivity) (by linarith [mul_le_of_le_one_left (sub_nonneg.2 low) β1]) (by norm_num)
      (mul_le_mul half (by linarith) (by norm_num) ℓ0.le)
  have error : (M : ℝ) ^ 2 * (1 / M / (1 / 2 * (1 / 2))) = 4 * M := by field_simp; norm_num
  exact ⟨by linarith [Nat.le_ceil (M ^ 2 * (β / ℓ) : ℝ), mul_le_mul_of_nonneg_left above (sq_nonneg (M : ℝ))],
    by linarith [Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg (M : ℝ)) (div_nonneg β0 ℓ0.le)),
      mul_le_mul_of_nonneg_left near (sq_nonneg (M : ℝ))]⟩

/-! ## Correctness -/

/-- The explicit combination separates the thresholds if the degree is of order `R + 1`, and the number of levels is of the order
of the degree and of `log (1 / (α - β))`. -/
theorem separates_explicitCombination {α : ℝ} {β : ℚ} {n s : ℕ} (β0 : (0 : ℝ) ≤ β) (gap : (β : ℝ) < α) (α1 : α ≤ 1)
    (degree : 8192 * (R α β + 1) ≤ n) (many : 19 * (4 * n + 1) < 2 ^ s) (precise : 22 ≤ (2 ^ 2 ^ s : ℕ) * (α - β) ^ 2) :
    (explicitCombination (offset β (2 ^ 2 ^ s)) n s).Separates α β := fun Y P => by
  have hM : ((2 ^ 2 ^ s : ℕ) : ℝ) = 2 ^ 2 ^ s := by simp
  generalize (2 ^ 2 ^ s : ℕ) = M at *
  have large : (22 : ℝ) ≤ M := precise.trans (mul_le_of_le_one_right M.cast_nonneg (pow_le_one₀ (by linarith) (by linarith)))
  obtain ⟨low, high⟩ := offset_bounds (M := M) β0 (gap.le.trans α1) (by linarith)
  have value := abs_le.1 (((bias P).abs_ex_le _).trans
    (ex_bias_le P fun _ hx => abs_shape_explicitCombination_sub_le (offset β M) many hM hx))
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_div_const, Law.ex_const, ← Combination.value_eq_ex_shape] at value
  have scale {a b : ℝ} (le : a ≤ b) : M ^ 2 * (a / Real.log 2) + M ^ 2 * (b - a) ≤ M ^ 2 * (b / Real.log 2) := by
    have := le_div_self (sub_nonneg.2 le) Real.log_two_pos (by numerical)
    rw [sub_div] at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg (M : ℝ))]
  refine ⟨fun far => ?_, fun near => ?_⟩
  · have mean := (le_roundedV_of_R_le β0 gap α1 degree).trans (le_ex_roundedV P n (β0.trans gap.le) far)
    linarith [value.1, scale (a := β) (b := (bias P).ex (roundedV n)) (by linarith [sq_nonneg (α - β)]),
      mul_le_mul_of_nonneg_left mean (sq_nonneg (M : ℝ)), mul_le_mul_of_nonneg_left precise (M.cast_nonneg (α := ℝ))]
  · have mean := (ex_roundedV_le P n).trans near
    linarith [value.2, scale mean, mul_le_mul_of_nonneg_left mean (sq_nonneg (M : ℝ))]

end StatisticalDifference
