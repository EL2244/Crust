import Mathlib
import Shared.Cryptography.Noise.FixedWeight
import Shared.Cryptography.Noise.UniformMatrices
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Fourier.Bias
import Shared.Probability.RandomSubsets
import Shared.LinearAlgebra.Numerical

/-! # Vectors of small weight -/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Finset Matrix Cube

variable {n r t : ℕ}

theorem card_str (n : ℕ) : Fintype.card (Str n) = 2 ^ n := by simp

theorem subsets_nonempty (le : t ≤ n) : ((univ : Finset (Fin n)).powersetCard t).Nonempty :=
  powersetCard_nonempty.2 (by simpa using le)

/-- The ones of a uniform vector of weight `t` are a uniform set of size `t`. -/
theorem fixedWeight_map_ones (le : t ≤ n) : (fixedWeight n t).map ones = unifOn _ (subsets_nonempty le) := by
  refine Law.ext_mass fun T => ?_
  obtain ⟨e, rfl⟩ := ones_bijective.2 T
  simp [Law.mass_map_of_injective _ ones_bijective.1, mass_fixedWeight le, mass_unifOn, card_ones]

/-- The chance that all `t` errors fall in a given set of positions. -/
theorem pr_fixedWeight_inside (le : t ≤ n) (T : Finset (Fin n)) :
    (fixedWeight n t).pr (ones · ⊆ T) = (#T).choose t / n.choose t := by
  rw [← Law.pr_map _ ones (· ⊆ T), fixedWeight_map_ones le, pr_powersetCard_subset _ (subset_univ T)]
  simp

/-- There are at most `2^(0.469 n)` vectors of weight at most `n / 10`. -/
theorem card_light_le (n : ℕ) : (#{x : Str n | 10 * hammingNorm x ≤ n} : ℝ) ≤ 2 ^ (0.469 * n : ℝ) := by
  refine (card_hammingBall_le_two_rpow (p := 1 / 10) (by norm_num) (by norm_num) 0 _ fun x hx => ?_).trans ?_
  · have : (10 * hammingNorm x : ℝ) ≤ n := by exact_mod_cast (mem_filter.1 hx).2
    simp only [hammingDist_zero_right, Fintype.card_fin]
    linarith
  have : binaryEntropy (1 / 10) ≤ 0.469 := by numerical
  rw [Fintype.card_fin, mul_comm]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)

/-- The Gilbert–Varshamov bound: a random code seldom has a nonzero word of weight at most `n / 10`. -/
theorem pr_light_codeword_le (r n : ℕ) :
    ((unif (Matrix (Fin r) (Fin n) F2)).pr fun H => ∃ x, x ≠ 0 ∧ 10 * hammingNorm x ≤ n ∧ H *ᵥ x = 0) ≤
      2 ^ (0.469 * n : ℝ) / 2 ^ r := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (card_light_le n) (by positivity))
  rw [div_eq_mul_one_div]
  refine le_trans (Law.pr_mono _ fun H ⟨x, h0, light, h⟩ => ⟨x, by simpa using light, h0, h⟩)
    (Law.pr_exists_mem_le_card_mul _ _ (E := fun x H => x ≠ 0 ∧ H *ᵥ x = 0) fun x _ => ?_)
  by_cases h0 : x = 0
  · simp [h0]
  simp only [ne_eq, h0, not_false_eq_true, true_and]
  rw [pr_eq_of_unif (Noise.law_mulVec h0)]
  simp

/-- A lower bound on the chance that a uniform set of size `t` falls in `r` given positions out of `n`. -/
theorem ratio_pow_le_choose_div_choose (lt : t < r) (le : r ≤ n) :
    ((r - t) / (n - t) : ℝ) ^ t ≤ r.choose t / n.choose t := by
  have hr : (t : ℝ) < r := by exact_mod_cast lt
  have hn : (r : ℝ) ≤ n := by exact_mod_cast le
  have product (a : ℕ) : (t.factorial * a.choose t : ℝ) = ∏ j ∈ range t, (a - j : ℝ) := by
    rw [prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_div_mul_left (r.choose t : ℝ) _ (c := (t.factorial : ℝ)) (by positivity), product, product, ← prod_div_distrib,
    pow_eq_prod_const]
  refine prod_le_prod₀ (fun _ _ => div_nonneg (by linarith) (by linarith)) fun j hj => ?_
  have : (j : ℝ) < t := mod_cast mem_range.1 hj
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end AlekhnovichSize
