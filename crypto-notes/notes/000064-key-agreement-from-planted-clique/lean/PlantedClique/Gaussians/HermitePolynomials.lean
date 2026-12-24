import Shared.LinearAlgebra.Taylor

/-!
# Hermite polynomials

Shifting a Gaussian vector `G` by `r S` multiplies its density by `exp (r x - r² v / 2)`, where `x = ⟨S, G⟩` and
`v = |S|²`. The Taylor coefficients of this function of `r` are Hermite polynomials, with the variance `v` as a second
variable. We define them by their recurrence, and then bound the error of a truncated series. There is no probability in
this file.
-/

noncomputable section

namespace PlantedClique

open Finset
open scoped Nat

/-! ## The coefficients of the likelihood ratio -/

/-- The likelihood ratio of a shift of strength `r`. -/
def shiftDensity (r x v : ℝ) : ℝ := Real.exp (r * x - r ^ 2 * v / 2)

/-- The coefficient of `r ^ j` in `shiftDensity r x v`. For `v = 1` it is Mathlib's `Polynomial.hermite j`, divided by
`j!`, as `aeval_hermite` shows. -/
def hermite : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, x, _ => x
  | j + 2, x, v => (x * hermite (j + 1) x v - v * hermite j x v) / (j + 2)

/-- The terms of the likelihood ratio whose degree is below `D`. -/
def truncatedDensity (D : ℕ) (r x v : ℝ) : ℝ := ∑ j ∈ range D, r ^ j * hermite j x v

section

variable {α : Type} [MeasurableSpace α] {x v : α → ℝ}

@[fun_prop] theorem measurable_hermite (j : ℕ) (hx : Measurable x) (hv : Measurable v) :
    Measurable fun a => hermite j (x a) (v a) :=
  match j with
  | 0 => measurable_const
  | 1 => hx
  | j + 2 => ((hx.mul (measurable_hermite _ hx hv)).sub (hv.mul (measurable_hermite j hx hv))).div measurable_const

@[fun_prop] theorem measurable_shiftDensity (r : ℝ) (hx : Measurable x) (hv : Measurable v) :
    Measurable fun a => shiftDensity r (x a) (v a) := by
  unfold shiftDensity; fun_prop

@[fun_prop] theorem measurable_truncatedDensity (D : ℕ) (r : ℝ) (hx : Measurable x) (hv : Measurable v) :
    Measurable fun a => truncatedDensity D r (x a) (v a) := by
  unfold truncatedDensity; fun_prop

end

/-- A crude bound, which follows from the recurrence. -/
theorem abs_hermite_le {x v B : ℝ} (hx : |x| ≤ B) (hv : |v| ≤ B ^ 2) : ∀ j, |hermite j x v| ≤ B ^ j
  | 0 => by simp [hermite]
  | 1 => by simpa [hermite] using hx
  | j + 2 => by
    have hB := (abs_nonneg x).trans hx
    rw [hermite, abs_div, abs_of_pos (by positivity : (0 : ℝ) < j + 2), div_le_iff₀ (by positivity)]
    calc _ ≤ B * B ^ (j + 1) + B ^ 2 * B ^ j := by
          grw [abs_sub, abs_mul, abs_mul, abs_hermite_le hx hv (j + 1), abs_hermite_le hx hv j, hx, hv]
      _ = B ^ (j + 2) * 2 := by ring
      _ ≤ _ := by gcongr; simp

/-- Each of the polynomials is the derivative of the next. -/
theorem hasDerivAt_hermite (x v : ℝ) : ∀ j, HasDerivAt (hermite (j + 1) · v) (hermite j x v) x
  | 0 => hasDerivAt_id x
  | 1 => by simp only [hermite]; differentiate; ring
  | j + 2 => ((((hasDerivAt_id x).mul (hasDerivAt_hermite x v (j + 1))).sub
      ((hasDerivAt_hermite x v j).const_mul v)).div_const _).congr_deriv <| by
    simp only [hermite, id]
    push_cast
    field

/-- For `v = 1` they are Mathlib's Hermite polynomials, divided by `j!`. -/
theorem aeval_hermite (j : ℕ) (x : ℝ) : (Polynomial.hermite j).aeval x = j ! * hermite j x 1 := by
  induction j generalizing x with
  | zero => simp [hermite]
  | succ j ih =>
    rw [Polynomial.hermite_succ, map_sub, map_mul, Polynomial.aeval_X, ← Polynomial.deriv_aeval, ih, funext ih]
    obtain _ | j := j
    · simp [hermite]
    rw [((hasDerivAt_hermite x 1 j).const_mul _).deriv, hermite, Nat.factorial_succ (j + 1)]
    push_cast
    field

/-- The `j`-th derivative of the likelihood ratio in the strength `r`. -/
private def derivative (x v : ℝ) (j : ℕ) (r : ℝ) : ℝ := j ! * (hermite j (x - r * v) v * shiftDensity r x v)

private theorem hasDerivAt_derivative (x v : ℝ) (j : ℕ) (r : ℝ) :
    HasDerivAt (derivative x v j) (derivative x v (j + 1) r) r := by
  have density : HasDerivAt (shiftDensity · x v) ((x - r * v) * shiftDensity r x v) r := by
    unfold shiftDensity; differentiate; ring
  have argument : HasDerivAt (fun r => x - r * v) (-v) r := by differentiate; ring
  unfold derivative
  obtain _ | j := j
  · simpa [hermite] using density
  refine ((((hasDerivAt_hermite _ v j).comp r argument).mul density).const_mul _).congr_deriv ?_
  simp only [hermite, Function.comp, Nat.factorial_succ (j + 1)]
  push_cast
  field

/-- So they are indeed the Taylor coefficients of the likelihood ratio. -/
theorem hermite_eq_iteratedDeriv (j : ℕ) (x v : ℝ) : hermite j x v = iteratedDeriv j (shiftDensity · x v) 0 / j ! := by
  suffices iteratedDeriv j (shiftDensity · x v) = derivative x v j by
    rw [this]; simp [derivative, shiftDensity, j.factorial_ne_zero]
  induction j with
  | zero => ext; simp [derivative, hermite]
  | succ j ih => rw [iteratedDeriv_succ, ih, deriv_eq (hasDerivAt_derivative x v j)]

/-- Likelihood ratios multiply, so by Leibniz's rule their coefficients are convolved. -/
theorem hermite_add (x v y w : ℝ) (j : ℕ) :
    hermite j (x + y) (v + w) = ∑ i ∈ range (j + 1), hermite i x v * hermite (j - i) y w := by
  have product : (shiftDensity · (x + y) (v + w)) = (shiftDensity · x v) * (shiftDensity · y w) := by
    ext r
    simp only [Pi.mul_apply, shiftDensity, ← Real.exp_add]
    ring_nf
  have smooth (x v : ℝ) : ContDiffAt ℝ j (shiftDensity · x v) 0 := by unfold shiftDensity; fun_prop
  rw [hermite_eq_iteratedDeriv, product, iteratedDeriv_mul (smooth x v) (smooth y w), sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [hermite_eq_iteratedDeriv, hermite_eq_iteratedDeriv, Nat.cast_choose ℝ (mem_range_succ_iff.1 hi)]
  field

/-! ## The error of the truncation -/

/-- Taylor's theorem for the likelihood ratio. -/
theorem abs_density_sub_le_of_bound {D : ℕ} {r x v M : ℝ} (hr : 0 ≤ r)
    (bound : ∀ t, 0 ≤ t → t ≤ r → |hermite D (x - t * v) v| * shiftDensity t x v ≤ M) :
    |shiftDensity r x v - truncatedDensity D r x v| ≤ M * r ^ D := by
  have last (t : ℝ) (ht : 0 ≤ t ∧ t ≤ r) : |derivative x v D t| ≤ D ! * M := by
    grw [← bound t ht.1 ht.2]
    simp [derivative, shiftDensity]
  have taylor := abs_sub_taylor_le (a := 0) (x := r) _ D (fun j _ t _ => hasDerivAt_derivative x v j t)
    fun t ht => last t (by simpa [hr] using ht)
  simpa [derivative, truncatedDensity, shiftDensity, hermite, Nat.factorial_ne_zero, abs_of_nonneg hr, mul_comm (r ^ _)]
    using taylor

section

variable {r s : ℝ} (D : ℕ) (hr : 0 ≤ r) (hs : 0 ≤ s) (z : ℝ)
include hr hs

private theorem abs_hermite_shift_le (short : r * s ≤ 1) :
    |hermite D (s * z - r * s ^ 2) (s ^ 2)| ≤ (s * (|z| + 1)) ^ D := by
  refine abs_hermite_le ?_ ?_ D
  · rw [show s * z - r * s ^ 2 = s * (z - r * s) by ring, abs_mul, abs_of_nonneg hs]
    gcongr
    linarith [abs_sub z (r * s), abs_of_nonneg (mul_nonneg hr hs)]
  · rw [abs_sq]
    exact pow_le_pow_left₀ hs (le_mul_of_one_le_right hs (by simp)) 2

/-- For a short shift we use Taylor's theorem. -/
private theorem abs_density_sub_le_of_short (short : r * s ≤ 1) :
    |shiftDensity r (s * z) (s ^ 2) - truncatedDensity D r (s * z) (s ^ 2)|
      ≤ (r * s) ^ D * ((|z| + 1) ^ D * Real.exp |z|) := by
  refine (abs_density_sub_le_of_bound (M := (s * (|z| + 1)) ^ D * Real.exp |z|) hr fun t low high => ?_).trans_eq
    (by rw [mul_pow, mul_pow]; ring)
  have shorter : t * s ≤ 1 := (mul_le_mul_of_nonneg_right high hs).trans short
  have exponent : t * (s * z) - t ^ 2 * s ^ 2 / 2 ≤ |z| := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self z) (mul_nonneg low hs),
      mul_le_of_le_one_left (abs_nonneg z) shorter, sq_nonneg (t * s)]
  exact mul_le_mul (abs_hermite_shift_le D low hs z shorter) (Real.exp_le_exp.2 exponent) (Real.exp_pos _).le
    (by positivity)

/-- For a long shift, each of the `D` terms is small enough by itself. -/
private theorem abs_truncatedDensity_le_of_long (long : 1 ≤ r * s) :
    |truncatedDensity D r (s * z) (s ^ 2)| ≤ D * ((r * s) ^ D * (|z| + 1) ^ D) := by
  have term (j) (hj : j ∈ range D) : |r ^ j * hermite j (s * z) (s ^ 2)| ≤ (r * s) ^ D * (|z| + 1) ^ D :=
    calc _ ≤ r ^ j * (s * (|z| + 1)) ^ j := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr j)]
          exact mul_le_mul_of_nonneg_left (by simpa using abs_hermite_shift_le j le_rfl hs z) (pow_nonneg hr j)
      _ = (r * s * (|z| + 1)) ^ j := by rw [← mul_pow, mul_assoc]
      _ ≤ (r * s * (|z| + 1)) ^ D :=
          pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le long (by simp)) (mem_range.1 hj).le
      _ = _ := mul_pow _ _ _
  grw [truncatedDensity, abs_sum_le_sum_abs, sum_le_sum term, sum_const, card_range, nsmul_eq_mul]

/-- The error of the truncation, for a signal of length `s` along which the noise has the component `z`. -/
theorem abs_density_sub_le : |shiftDensity r (s * z) (s ^ 2) - truncatedDensity D r (s * z) (s ^ 2)|
    ≤ (r * s) ^ D * (shiftDensity r (s * z) (s ^ 2) + (|z| + 1) ^ D * (Real.exp |z| + D)) := by
  have pos : 0 < shiftDensity r (s * z) (s ^ 2) := Real.exp_pos _
  obtain short | long := le_total (r * s) 1
  · have spare : 0 ≤ (r * s) ^ D * (shiftDensity r (s * z) (s ^ 2) + (|z| + 1) ^ D * D) := by positivity
    linarith [abs_density_sub_le_of_short D hr hs z short]
  · have spare : 0 ≤ (r * s) ^ D * ((|z| + 1) ^ D * Real.exp |z|) := by positivity
    refine (abs_sub _ _).trans ?_
    linarith [abs_of_pos pos, le_mul_of_one_le_left pos.le (one_le_pow₀ (n := D) long),
      abs_truncatedDensity_le_of_long D hr hs z long]

end

end PlantedClique
