import Shared.LinearAlgebra.MeanValue
import Shared.LinearAlgebra.Binomial
/-!
# A series for the sign

The sign of g is g (1 - (1 - g²))^(-1/2), which is the sum of C(2j, j) 4^(-j) g (1 - g²)^j over all j ≥ 0. The paper
bounds the terms with j > k one by one. We stop at j = k and bound the remainder by the mean value theorem, since the
derivative of the partial sum is a multiple of (1 - g²)^k.
-/
noncomputable section
namespace FourierGrowth
open Finset

/-- The coefficient C(2j, j) / 4^j. -/
def signCoeff (j : ℕ) : ℝ := j.centralBinom / 4 ^ j

theorem signCoeff_succ (j : ℕ) : (2 * j + 2) * signCoeff (j + 1) = (2 * j + 1) * signCoeff j := by
  rw [signCoeff, signCoeff, Nat.cast_centralBinom_succ, pow_succ]
  field_simp
  ring

theorem signCoeff_nonneg (j : ℕ) : 0 ≤ signCoeff j := div_nonneg (Nat.cast_nonneg _) (by positivity)

theorem signCoeff_le_one (j : ℕ) : signCoeff j ≤ 1 :=
  div_le_one_of_le₀ (mod_cast j.centralBinom_le_four_pow) (by positivity)

/-- The series for the sign of `g`, up to the term j = k. -/
def signSeries (k : ℕ) (g : ℝ) : ℝ := ∑ j ∈ range (k + 1), signCoeff j * (g * (1 - g ^ 2) ^ j)

theorem signSeries_one (k : ℕ) : signSeries k 1 = 1 := by simp [signSeries, sum_range_succ', signCoeff]

theorem signSeries_neg (k : ℕ) (g : ℝ) : signSeries k (-g) = -signSeries k g := by simp [signSeries]

theorem hasDerivAt_signSeries (k : ℕ) (g : ℝ) :
    HasDerivAt (signSeries k) ((2 * k + 1) * signCoeff k * (1 - g ^ 2) ^ k) g := by
  induction k with
  | zero =>
    rw [show signSeries 0 = fun g => g from funext fun g => by simp [signSeries, signCoeff]]
    exact (hasDerivAt_id' g).congr_deriv (by simp [signCoeff])
  | succ k ih =>
    have term := (hasDerivAt_id' g).fun_mul (((hasDerivAt_pow 2 g).const_sub 1).fun_pow (k + 1))
    rw [show signSeries (k + 1) = _ from funext fun g => sum_range_succ _ (k + 1)]
    refine (ih.fun_add (term.const_mul (signCoeff (k + 1)))).congr_deriv ?_
    rw [← signCoeff_succ, Nat.add_sub_cancel]
    push_cast
    ring

/-- Within δ/2 of 1, the error of the series is at most (2k + 1) δ^k. -/
theorem abs_one_sub_signSeries_le (k : ℕ) {g δ : ℝ} (small : δ ≤ 1) (lower : 1 - δ / 2 ≤ g) (upper : g ≤ 1) :
    |1 - signSeries k g| ≤ (2 * k + 1) * δ ^ k := by
  have hδ : 0 ≤ δ := by linarith
  have slope : ∀ y ∈ Set.Icc g 1, |(2 * k + 1) * signCoeff k * (1 - y ^ 2) ^ k| ≤ (2 * k + 1) * δ ^ k := by
    rintro y ⟨left, right⟩
    have nonneg : 0 ≤ 1 - y ^ 2 := by nlinarith
    have := signCoeff_nonneg k
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) (signCoeff_le_one k))
      (pow_le_pow_left₀ nonneg (by nlinarith) k) (by positivity) (by positivity)
  have meanValue := abs_sub_le_mul_of_hasDerivAt (fun y _ => hasDerivAt_signSeries k y) slope
    (Set.left_mem_Icc.2 upper) (Set.right_mem_Icc.2 upper)
  rw [signSeries_one] at meanValue
  exact meanValue.trans (mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩))

end FourierGrowth
