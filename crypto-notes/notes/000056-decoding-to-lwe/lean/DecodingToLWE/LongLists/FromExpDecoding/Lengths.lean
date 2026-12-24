import DecodingToLWE.Preliminaries.LargeNumbers

/-! # The length of a code with a given number of errors

Exp-Decoding speaks of ⌈N ^ b⌉ errors at length N. The proof chooses the number `t` of errors first, so it takes the largest even
length up to t ^ β, where β = 1 / b > 1. These are the facts about that length that it needs. -/

noncomputable section
namespace DecodingToLWE
open Filter

/-- Half the length of the code with `t` errors. -/
def halfLength (β : ℝ) (t : ℕ) : ℕ := ⌊(t : ℝ) ^ β / 2⌋₊

theorem halfLength_le (β : ℝ) (t : ℕ) : (halfLength β t : ℝ) ≤ (t : ℝ) ^ β / 2 := Nat.floor_le (by positivity)

theorem lt_halfLength (β : ℝ) (t : ℕ) : (t : ℝ) ^ β / 2 < halfLength β t + 1 := Nat.lt_floor_add_one _

/-- Rounding down loses at most a factor of two. -/
theorem le_two_mul_mul_div {t c : ℕ} (c0 : 0 < c) (le : c ≤ t) : t ≤ 2 * c * (t / c) := by
  linarith only [Nat.lt_mul_div_succ t c0, Nat.le_mul_of_pos_right c (Nat.div_pos le c0)]

/-! ## Upper bounds -/

theorem halfLength_polynomial (β : ℝ) : ∃ q : ℕ, ∀ t ≥ 1, 2 * halfLength β t ≤ t ^ q := by
  obtain ⟨q, above⟩ := exists_nat_ge β
  refine ⟨q, fun t pos => ?_⟩
  have : 2 * (halfLength β t : ℝ) ≤ (t : ℝ) ^ q := by
    linarith only [halfLength_le β t, Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) above, Real.rpow_natCast t q]
  exact_mod_cast this

theorem halfLength_subexponential (β : ℝ) {C : ℕ} (C0 : 0 < C) : ∀ᶠ t : ℕ in atTop, 2 * halfLength β t ≤ 2 ^ (t / C) := by
  obtain ⟨q, polynomial⟩ := halfLength_polynomial β
  obtain ⟨i₀, slow⟩ := eventually_atTop.1 (Large.pow_le_two_pow ((2 * C) ^ q) q)
  filter_upwards [eventually_ge_atTop (i₀ * C + C)] with t large
  calc 2 * halfLength β t ≤ (2 * C * (t / C)) ^ q :=
        (polynomial t (by omega)).trans (Nat.pow_le_pow_left (le_two_mul_mul_div C0 (by omega)) q)
    _ ≤ 2 ^ (t / C) := (mul_pow ..).trans_le (slow _ ((Nat.le_div_iff_mul_le C0).2 (by omega)))

/-- With O(j) errors, even the square of the logarithm of the length is far below `j`. -/
theorem halfLength_log (β : ℝ) {m : ℕ} (m0 : 0 < m) :
    ∀ᶠ j : ℕ in atTop, ∃ k, halfLength β (m * j) ≤ 2 ^ k ∧ 23 * (k + 1) ^ 2 ≤ j := by
  obtain ⟨q, polynomial⟩ := halfLength_polynomial β
  filter_upwards [eventually_ge_atTop m, Large.lg (eventually_ge_atTop 1), Large.lg_pow_le (23 * (4 * q + 1) ^ 2) 2]
    with j large one small
  have top := (Nat.lt_pow_succ_log_self one_lt_two j).le
  generalize Nat.log 2 j = i at one small top
  replace polynomial := polynomial _ (Nat.mul_pos m0 (m0.trans_le large))
  refine ⟨(i + 1 + (i + 1)) * q, le_trans (by omega) (polynomial.trans ?_), le_trans ?_ small⟩
  · rw [pow_mul, pow_add]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (large.trans top) top) q
  · rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith only [one, Nat.mul_le_mul_left q one]) 2)

/-! ## Lower bounds -/

variable {β : ℝ} (hβ : 1 < β)
include hβ

/-- t ^ β grows faster than t. -/
theorem rpow_superlinear (M : ℝ) : ∀ᶠ t : ℕ in atTop, M ≤ (t : ℝ) ^ (β - 1) ∧ (t : ℝ) ^ β = (t : ℝ) ^ (β - 1) * t := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hβ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M] with t large
  exact ⟨large, by rw [← Real.rpow_add_one' t.cast_nonneg (by linarith), sub_add_cancel]⟩

theorem halfLength_superlinear (C : ℕ) : ∀ᶠ t : ℕ in atTop, C * t ≤ halfLength β t := by
  filter_upwards [rpow_superlinear hβ (2 * C)] with t ⟨steep, split⟩
  refine Nat.le_floor ?_
  rw [Nat.cast_mul]
  linarith only [split, mul_le_mul_of_nonneg_right steep t.cast_nonneg]

/-- With many more errors, the code is longer by far more than that factor. -/
theorem halfLength_mul (M T : ℕ) : ∀ᶠ G : ℕ in atTop, ∀ l, M * G * halfLength β (T * l) ≤ halfLength β (G * l) := by
  filter_upwards [rpow_superlinear hβ (M * (T : ℝ) ^ β)] with G ⟨steep, split⟩ l
  have short := halfLength_le β (T * l)
  rw [Nat.cast_mul, Real.mul_rpow T.cast_nonneg l.cast_nonneg] at short
  refine Nat.le_floor ?_
  rw [Nat.cast_mul G l, Real.mul_rpow G.cast_nonneg l.cast_nonneg, split]
  push_cast
  linarith [mul_le_mul_of_nonneg_left short (mul_nonneg M.cast_nonneg G.cast_nonneg),
    mul_le_mul_of_nonneg_right steep (mul_nonneg G.cast_nonneg (Real.rpow_nonneg l.cast_nonneg β))]

/-- At this length Exp-Decoding has exactly `t` errors. -/
theorem errors_at_halfLength : ∀ᶠ t : ℕ in atTop, ⌈((2 * halfLength β t : ℕ) : ℝ) ^ β⁻¹⌉₊ = t := by
  filter_upwards [rpow_superlinear hβ 2, eventually_ge_atTop 2] with t ⟨steep, split⟩ two
  have two' : (2 : ℝ) ≤ t := by exact_mod_cast two
  have pos : (0 : ℝ) < t - 1 := by linarith
  rw [Nat.ceil_eq_iff (by omega), Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith),
    Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith), Nat.cast_sub (by omega)]
  push_cast
  have before : ((t : ℝ) - 1) ^ β ≤ (t : ℝ) ^ (β - 1) * (t - 1) := by
    rw [← div_le_iff₀ pos, ← Real.rpow_sub_one pos.ne']
    exact Real.rpow_le_rpow pos.le (by linarith) (by linarith)
  exact ⟨by linarith [lt_halfLength β t], by linarith [halfLength_le β t]⟩

end DecodingToLWE
