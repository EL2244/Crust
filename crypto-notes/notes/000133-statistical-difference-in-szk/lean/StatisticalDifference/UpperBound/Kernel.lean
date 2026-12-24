import Shared.LinearAlgebra.Chebyshev

/-!
# A polynomial that is concentrated near zero (Lemma 6.1, step 1)

`peak n` has height `d = n + 1` and width about `1 / d`, and beyond that it decays like `1 / t`. Its fourth power is Jackson's
kernel, up to a change of variable. The paper takes `T_d(t) / t` for odd `d`. We take `U_n(1 - t²)`, with the Chebyshev
polynomial of the second kind, which obeys the same three bounds and has binomial coefficients.
-/

noncomputable section
namespace StatisticalDifference
open Polynomial Chebyshev

/-- The fourth root of the kernel. -/
def peak (n : ℕ) (t : ℝ) : ℝ := (U ℝ n).eval (1 - t ^ 2)

variable {t : ℝ}

theorem peak_zero (t : ℝ) : peak 0 t = 1 := by simp [peak]

theorem peak_one (t : ℝ) : peak 1 t = 2 * (1 - t ^ 2) := by simp [peak]

theorem peak_add_two (n : ℕ) (t : ℝ) : peak (n + 2) t = 2 * (1 - t ^ 2) * peak (n + 1) t - peak n t := U_eval_add_two n _

/-- The height. -/
theorem abs_peak_le (n : ℕ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : |peak n t| ≤ n + 1 :=
  abs_eval_U_real_le n (abs_le.2 ⟨by linarith [pow_le_one₀ (n := 2) h0 h1], by linarith [sq_nonneg t]⟩)

/-- The decay. -/
theorem mul_abs_peak_le (n : ℕ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * |peak n t| ≤ 1 := by
  have sine : t ^ 2 ≤ 1 - (1 - t ^ 2) ^ 2 := by linarith [mul_le_of_le_one_right (sq_nonneg t) (pow_le_one₀ (n := 2) h0 h1)]
  refine (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).1 ?_)
  rw [mul_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_right sine (sq_nonneg _)).trans (one_sub_sq_mul_eval_U_sq_le_one n _)

/-- The width. The recurrence bounds the second differences in `n`, and we sum them twice. -/
theorem le_peak (n : ℕ) (h0 : 0 ≤ t) (near : (n + 1) * t ≤ 1) : 2 / 3 * (n + 1) ≤ peak n t := by
  have h1 : t ≤ 1 := by linarith [mul_nonneg (n.cast_nonneg (α := ℝ)) h0]
  have slope (n : ℕ) : 1 - (n + 1) * (n + 2) * t ^ 2 ≤ peak (n + 1) t - peak n t := by
    induction n with
    | zero => rw [peak_one, peak_zero]; push_cast; linarith
    | succ n ih =>
      have height := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_peak_le (n + 1) h0 h1)) (sq_nonneg t)
      rw [peak_add_two]
      push_cast at height ⊢
      linarith
  have value (n : ℕ) : n + 1 - n * (n + 1) * (n + 2) * t ^ 2 / 3 ≤ peak n t := by
    induction n with
    | zero => simp [peak_zero]
    | succ n ih => push_cast; linarith [slope n]
  have pos : (0 : ℝ) ≤ n + 1 := by positivity
  linarith [value n, mul_le_of_le_one_right pos (pow_le_one₀ (n := 2) (mul_nonneg pos h0) near), mul_nonneg pos (sq_nonneg t)]

/-! ## The coefficients -/

/-- `peak n t` as a polynomial in `t ^ 2`. -/
def peakPolynomial (n : ℕ) : ℚ[X] := (U ℚ n).comp (1 - X)

theorem peakPolynomial_add_two (n : ℕ) :
    peakPolynomial (n + 2) = 2 * (peakPolynomial (n + 1) - X * peakPolynomial (n + 1)) - peakPolynomial n := by
  simp [peakPolynomial, mul_assoc, sub_mul]

theorem aeval_peakPolynomial (n : ℕ) (t : ℝ) : (peakPolynomial n).aeval (t ^ 2) = peak n t := by
  simp [peakPolynomial, peak, aeval_comp]

theorem coeff_peakPolynomial : ∀ n k, (peakPolynomial n).coeff k = (-2) ^ k * (n + k + 1).choose (2 * k + 1)
  | 0, 0 => by simp [peakPolynomial]
  | 0, k + 1 => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp [peakPolynomial, coeff_one]
  | 1, 0 => by simp [peakPolynomial]
  | 1, 1 => by simp [peakPolynomial, coeff_one]
  | 1, k + 2 => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp [peakPolynomial, coeff_one, coeff_X]
  | n + 2, 0 => by
    rw [peakPolynomial_add_two, coeff_sub, coeff_ofNat_mul, coeff_sub, coeff_X_mul_zero, coeff_peakPolynomial n,
      coeff_peakPolynomial (n + 1)]
    simp only [mul_zero, zero_add, Nat.choose_one_right]
    push_cast
    ring
  | n + 2, k + 1 => by
    rw [peakPolynomial_add_two, coeff_sub, coeff_ofNat_mul, coeff_sub, coeff_X_mul, coeff_peakPolynomial n,
      coeff_peakPolynomial (n + 1), coeff_peakPolynomial (n + 1), show n + 2 + (k + 1) = n + 1 + k + 1 + 1 by omega,
      show n + (k + 1) = n + 1 + k by omega, ← add_assoc (n + 1), show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    generalize n + 1 + k + 1 = N
    simp only [Nat.choose_succ_succ]
    push_cast
    ring

theorem natDegree_peakPolynomial_le (n : ℕ) : (peakPolynomial n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun k lt => by rw [coeff_peakPolynomial, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- The coefficient of `t ^ (2 * k)` in the kernel. -/
def kernelCoeff (n k : ℕ) : ℚ := (peakPolynomial n ^ 4).coeff k

theorem sum_kernelCoeff (n : ℕ) (t : ℝ) : ∑ k ∈ Finset.range (4 * n + 1), kernelCoeff n k * t ^ (2 * k) = peak n t ^ 4 := by
  have degree : (peakPolynomial n ^ 4).natDegree < 4 * n + 1 :=
    Nat.lt_succ_of_le (natDegree_pow_le_of_le 4 (natDegree_peakPolynomial_le n))
  simp only [← aeval_peakPolynomial, ← map_pow, aeval_eq_sum_range' degree, kernelCoeff, pow_mul, Rat.smul_def]

end StatisticalDifference
