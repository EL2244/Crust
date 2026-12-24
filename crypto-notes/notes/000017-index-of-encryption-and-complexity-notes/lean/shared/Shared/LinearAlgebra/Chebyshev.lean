import Mathlib

/-! # Chebyshev polynomials

Additions to Mathlib's theory of the polynomials with `T n (cos θ) = cos (n θ)` and `U n (cos θ) * sin θ = sin ((n + 1) θ)`:
the size of `U n` on `[-1, 1]` and the growth of `T n` outside it. The index is an integer, and here it is never negative. -/

namespace Polynomial.Chebyshev

section Ring

variable (R : Type*) [CommRing R]

/-- The polynomial form of `cos² + sin² = 1`. -/
theorem T_sq_add_mul_U_sq (n : ℕ) : T R (n + 1) ^ 2 + (1 - X ^ 2) * U R n ^ 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_assoc (n : ℤ), one_add_one_eq_two, T_eq_X_mul_T_sub_pol_U, U_eq_X_mul_U_add_T]
    linear_combination ih

theorem natDegree_T_le (n : ℕ) : (T R n).natDegree ≤ n :=
  map_T (Int.castRingHom R) n ▸ natDegree_map_le.trans (natDegree_T ℤ n).le

theorem natDegree_U_le (n : ℕ) : (U R n).natDegree ≤ n :=
  map_U (Int.castRingHom R) n ▸ natDegree_map_le.trans (natDegree_U_natCast ℤ n).le

theorem coeff_T_add_two (n j : ℕ) :
    (T R (n + 2 : ℕ)).coeff (j + 1) = 2 * (T R (n + 1 : ℕ)).coeff j - (T R n).coeff (j + 1) := by
  push_cast
  rw [T_add_two, mul_assoc, two_mul, coeff_sub, coeff_add, coeff_X_mul, two_mul]

theorem coeff_T_self (n : ℕ) : (T R n).coeff n = 2 ^ (n - 1) := by
  have h := leadingCoeff_T ℤ n
  rw [leadingCoeff, natDegree_T, Int.natAbs_natCast] at h
  rw [← map_T (Int.castRingHom R), coeff_map, h, map_pow, map_ofNat]

variable {R}

theorem T_eval_add_two (n : ℕ) (x : R) :
    (T R (n + 2 : ℕ)).eval x = 2 * x * (T R (n + 1 : ℕ)).eval x - (T R n).eval x := by simp

theorem U_eval_add_two (n : ℕ) (x : R) :
    (U R (n + 2 : ℕ)).eval x = 2 * x * (U R (n + 1 : ℕ)).eval x - (U R n).eval x := by simp

/-- The values of the Chebyshev polynomials are determined by their recurrence. -/
theorem T_eval_eq_of_recurrence {x : R} (c : ℕ → R) (h₀ : c 0 = 1) (h₁ : c 1 = x)
    (h : ∀ n, c (n + 2) = 2 * x * c (n + 1) - c n) : ∀ n : ℕ, (T R n).eval x = c n
  | 0 => by simp [h₀]
  | 1 => by simp [h₁]
  | n + 2 => by rw [T_eval_add_two, h, T_eval_eq_of_recurrence c h₀ h₁ h n, T_eval_eq_of_recurrence c h₀ h₁ h (n + 1)]

end Ring

/-! ## On `[-1, 1]` -/

open Real

variable {x δ : ℝ}

theorem abs_eval_U_real_le (n : ℕ) (hx : |x| ≤ 1) : |(U ℝ n).eval x| ≤ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [U_eq_X_mul_U_add_T, eval_add, eval_mul, eval_X]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_eval_T_real_le_one _ hx))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

theorem one_sub_sq_mul_eval_U_sq_le_one (n : ℕ) (x : ℝ) : (1 - x ^ 2) * (U ℝ n).eval x ^ 2 ≤ 1 := by
  have := congrArg (eval x) (T_sq_add_mul_U_sq ℝ n)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X] at this
  linarith [sq_nonneg ((T ℝ (n + 1)).eval x)]

/-! ## Outside `[-1, 1]` -/

theorem eval_T_real_add_div_two {a b : ℝ} (h : a * b = 1) (n : ℕ) : (T ℝ n).eval ((a + b) / 2) = (a ^ n + b ^ n) / 2 :=
  T_eval_eq_of_recurrence (fun n => (a ^ n + b ^ n) / 2) (by norm_num) (by simp)
    (fun n => by linear_combination -(a ^ n + b ^ n) / 2 * h) n

theorem eval_T_real_eq_of_one_le (n : ℕ) (hx : 1 ≤ x) :
    (T ℝ n).eval x = ((x + √(x ^ 2 - 1)) ^ n + (x - √(x ^ 2 - 1)) ^ n) / 2 := by
  rw [← eval_T_real_add_div_two (by linear_combination -sq_sqrt (sub_nonneg.2 (one_le_pow₀ (n := 2) hx)))]
  congr 1
  ring

private theorem sqrt_sq_sub_one_le (hx : 1 ≤ x) : √(x ^ 2 - 1) ≤ x :=
  (sqrt_le_sqrt (by linarith)).trans (sqrt_sq (by linarith)).le

theorem pow_div_two_le_eval_T_real (n : ℕ) (hx : 1 ≤ x) : (x + √(x ^ 2 - 1)) ^ n / 2 ≤ (T ℝ n).eval x := by
  linarith [eval_T_real_eq_of_one_le n hx, pow_nonneg (sub_nonneg.2 (sqrt_sq_sub_one_le hx)) n]

theorem eval_T_real_le_pow (n : ℕ) (hx : 1 ≤ x) : (T ℝ n).eval x ≤ (x + √(x ^ 2 - 1)) ^ n := by
  have : (x - √(x ^ 2 - 1)) ^ n ≤ (x + √(x ^ 2 - 1)) ^ n :=
    pow_le_pow_left₀ (sub_nonneg.2 (sqrt_sq_sub_one_le hx)) (by linarith [sqrt_nonneg (x ^ 2 - 1)]) n
  linarith [eval_T_real_eq_of_one_le n hx]

theorem eval_T_real_le_two_mul_pow (n : ℕ) (hx : 1 ≤ x) : (T ℝ n).eval x ≤ (2 * x) ^ n :=
  (eval_T_real_le_pow n hx).trans (pow_le_pow_left₀ (by positivity) (by linarith [sqrt_sq_sub_one_le hx]) n)

/-- Just outside `[-1, 1]`, the growth is at least quadratic in the degree. -/
theorem one_add_sq_mul_le_eval_T_real (n : ℕ) (hδ : 0 ≤ δ) : 1 + n ^ 2 * δ ≤ (T ℝ n).eval (1 + δ) := by
  suffices 1 + n ^ 2 * δ ≤ (T ℝ n).eval (1 + δ) ∧
      (2 * n + 1) * δ ≤ (T ℝ (n + 1 : ℕ)).eval (1 + δ) - (T ℝ n).eval (1 + δ) from this.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [T_eval_add_two]
    push_cast at ih ⊢
    have h : 1 + (n + 1) ^ 2 * δ ≤ (T ℝ (n + 1)).eval (1 + δ) := by linarith [ih.1, ih.2]
    have := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (by positivity)).trans h) hδ
    exact ⟨h, by linarith [ih.2]⟩

/-- The growth is exponential in `n √δ`. -/
theorem one_add_sqrt_pow_le_eval_T_real (n : ℕ) (hδ : 0 ≤ δ) : (1 + √(2 * δ)) ^ n / 2 ≤ (T ℝ n).eval (1 + δ) := by
  have : (1 + √(2 * δ)) ^ n ≤ (1 + δ + √((1 + δ) ^ 2 - 1)) ^ n :=
    pow_le_pow_left₀ (by positivity) (add_le_add (by linarith) (sqrt_le_sqrt (by linarith [sq_nonneg δ]))) n
  linarith [pow_div_two_le_eval_T_real n (x := 1 + δ) (by linarith)]

theorem eval_T_real_le_exp (n : ℕ) (hδ : 0 ≤ δ) : (T ℝ n).eval (1 + δ) ≤ exp (n * √(2 * δ)) := by
  refine (eval_T_real_le_pow n (by linarith)).trans ?_
  rw [exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ δ = s ^ 2 / 2 := ⟨√(2 * δ), sqrt_nonneg _, by rw [sq_sqrt (by linarith)]; ring⟩
  have root : √((1 + s ^ 2 / 2) ^ 2 - 1) ≤ s + s ^ 3 / 8 :=
    (sqrt_le_sqrt (by linarith [pow_nonneg hs 6])).trans (sqrt_sq (by positivity)).le
  have series := sum_le_exp_of_nonneg hs 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at series
  rw [mul_div_cancel₀ _ two_ne_zero, sqrt_sq hs]
  linarith [pow_nonneg hs 3]

end Polynomial.Chebyshev
