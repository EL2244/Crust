import StatisticalDifference.Exponent
import StatisticalDifference.Idea.Bias
import StatisticalDifference.UpperBound.Kernel

/-!
# A V with a rounded corner (Lemma 6.1)

Integrating the kernel twice gives an even convex polynomial `f` that follows `|x|`, except that it rounds off the corner over
a width of about `1 / n`. By convexity, `f(Δ) ≤ E f(θ) ≤ Δ`, so it separates the thresholds as soon as `f(α) > β`.

The paper chooses the degree by cases. Here one inequality covers both: a degree of order `r` gives
`f(x) ≥ r x² / (1 - x + r x)`, and this exceeds `β` at `x = α` exactly when `r > R(α, β)`. That is where the formula for `R`
comes from.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Finset

namespace RoundedV

/-- The kernel, integrated once. -/
def G (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (4 * n + 1), kernelCoeff n k / (2 * k + 1) * x ^ (2 * k + 1)

/-- The kernel, integrated twice. -/
def F (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (4 * n + 1), kernelCoeff n k / ((2 * k + 2) * (2 * k + 1)) * x ^ (2 * (k + 1))

variable (n : ℕ) {x c : ℝ}

theorem hasDerivAt_G (x : ℝ) : HasDerivAt (G n) (peak n x ^ 4) x := by
  rw [← sum_kernelCoeff]
  refine HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (2 * k + 1) x).const_mul _).congr_deriv ?_
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp

theorem hasDerivAt_F (x : ℝ) : HasDerivAt (F n) (G n x) x := by
  refine HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (2 * (k + 1)) x).const_mul _).congr_deriv ?_
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  push_cast
  field_simp

@[simp] theorem G_zero : G n 0 = 0 := by simp [G]

@[simp] theorem F_zero : F n 0 = 0 := by simp [F]

theorem F_abs (x : ℝ) : F n |x| = F n x := by simp only [F, pow_mul, sq_abs]

/-! ## Convexity -/

theorem G_nonneg (h : 0 ≤ x) : 0 ≤ G n x :=
  (G_zero n).ge.trans (monotone_of_hasDerivAt_nonneg (hasDerivAt_G n) (fun _ => by positivity) h)

theorem tangent_le (x y : ℝ) : F n x + G n x * (y - x) ≤ F n y :=
  (convexOn_of_hasDerivAt2_nonneg (s := Set.univ) (fun x _ => hasDerivAt_F n x) (fun x _ => hasDerivAt_G n x)
    fun _ _ => by positivity).tangent_le (hasDerivAt_F n x) trivial trivial

theorem F_nonneg (x : ℝ) : 0 ≤ F n x := by simpa using tangent_le n 0 x

theorem le_chord (h0 : 0 ≤ c) (h1 : c ≤ 1) (x : ℝ) : F n (c * x) ≤ c * F n x := by
  have left := mul_le_mul_of_nonneg_left (tangent_le n (c * x) 0) (sub_nonneg.2 h1)
  rw [F_zero] at left
  linarith [mul_le_mul_of_nonneg_left (tangent_le n (c * x) x) h0]

/-! ## The mass of the kernel lies near zero -/

theorem le_G (h0 : 0 ≤ x) (near : (n + 1) * x ≤ 1) : (n + 1) ^ 4 / 7 * x ≤ G n x := by
  have := le_of_hasDerivAt_nonneg (f := fun t => G n t - (n + 1) ^ 4 / 7 * t) h0
    (fun t _ => (hasDerivAt_G n t).sub ((hasDerivAt_id' t).const_mul _)) fun t ht => by
      have wide := le_peak n ht.1.le ((mul_le_mul_of_nonneg_left ht.2.le (by positivity)).trans near)
      linarith [pow_le_pow_left₀ (by positivity) wide 4, show (0 : ℝ) ≤ (n + 1) ^ 4 by positivity]
  simpa using this

theorem le_F (h0 : 0 ≤ x) (near : (n + 1) * x ≤ 1) : (n + 1) ^ 4 / 14 * (x * x) ≤ F n x := by
  have := le_of_hasDerivAt_nonneg (f := fun t => F n t - (n + 1) ^ 4 / 14 * (t * t)) h0
    (fun t _ => (hasDerivAt_F n t).sub (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul _)) fun t ht => by
      linarith [le_G n ht.1.le ((mul_le_mul_of_nonneg_left ht.2.le (by positivity)).trans near)]
  simpa using this

/-- The integral of `peak n ^ 2` over `[0, 1]` is at most `4 d`, since `|peak n t| ≤ 2 d / (1 + d t)`. -/
theorem sub_le_of_deriv_le {g g' : ℝ → ℝ} (deriv : ∀ t, HasDerivAt g (g' t) t) (c0 : 0 ≤ c)
    (le : ∀ t, 0 ≤ t → t ≤ 1 → g' t ≤ c * peak n t ^ 2) : g 1 - g 0 ≤ 4 * (n + 1) * c := by
  have d0 : (0 : ℝ) < n + 1 := by positivity
  have pos {t : ℝ} (h : 0 ≤ t) : 0 < 1 + (n + 1) * t := by positivity
  have := ge_of_hasDerivAt_nonpos (f := fun t => g t + 4 * (n + 1) * c / (1 + (n + 1) * t))
    (f' := fun t => g' t - c * (2 * (n + 1) / (1 + (n + 1) * t)) ^ 2) zero_le_one
    (fun t ht => ((deriv t).add ((hasDerivAt_const t _).div (((hasDerivAt_id' t).const_mul _).const_add 1)
      (pos ht.1).ne')).congr_deriv (by rw [div_pow]; ring)) fun t ht => by
      have bound : |peak n t| ≤ 2 * (n + 1) / (1 + (n + 1) * t) := (le_div_iff₀ (pos ht.1.le)).2 (by
        linarith [abs_peak_le n ht.1.le ht.2.le, mul_le_of_le_one_right d0.le (mul_abs_peak_le n ht.1.le ht.2.le)])
      exact sub_nonpos.2 ((le t ht.1.le ht.2.le).trans
        (mul_le_mul_of_nonneg_left ((sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) bound 2)) c0))
  simp only [mul_zero, add_zero, div_one] at this
  linarith [show 0 ≤ 4 * (n + 1) * c / (1 + (n + 1) * 1) by positivity]

/-- The mass of the kernel, the paper's `I`. -/
theorem G_one_le : G n 1 ≤ 4 * (n + 1) ^ 3 := by
  have := sub_le_of_deriv_le n (c := (n + 1) ^ 2) (hasDerivAt_G n) (by positivity) fun t h0 h1 => by
    have height := (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_peak_le n h0 h1) 2)
    linarith [mul_le_mul_of_nonneg_right height (sq_nonneg (peak n t))]
  linarith [G_zero n]

/-- The first moment of the kernel, the paper's `I δ`. -/
theorem G_sub_F_le : G n 1 - F n 1 ≤ 4 * (n + 1) ^ 2 := by
  have := sub_le_of_deriv_le n (c := n + 1) (g := fun t => t * G n t - F n t)
    (fun t => ((hasDerivAt_id' t).mul (hasDerivAt_G n t)).sub (hasDerivAt_F n t)) (by positivity) fun t h0 h1 => by
      have both := mul_le_mul (mul_abs_peak_le n h0 h1) (abs_peak_le n h0 h1) (abs_nonneg _) zero_le_one
      rw [mul_assoc, abs_mul_abs_self] at both
      linarith [mul_le_mul_of_nonneg_right both (sq_nonneg (peak n t))]
  linarith [F_zero n]

theorem le_F_one (large : (224 : ℝ) ≤ n + 1) : (n + 1) ^ 3 / 8 ≤ F n 1 := by
  have d0 : (0 : ℝ) < n + 1 := by positivity
  have mass := (le_G n (inv_pos.2 d0).le (mul_inv_cancel₀ d0.ne').le).trans
    (monotone_of_hasDerivAt_nonneg (hasDerivAt_G n) (fun _ => by positivity) (inv_le_one_of_one_le₀ (by linarith)))
  rw [show ((n : ℝ) + 1) ^ 4 / 7 * (n + 1 : ℝ)⁻¹ = (n + 1) ^ 3 / 7 by field_simp] at mass
  linarith [G_sub_F_le n, mul_le_mul_of_nonneg_right large (sq_nonneg ((n : ℝ) + 1))]

end RoundedV

/-! ## The polynomial -/

open RoundedV

/-- The polynomial `f` of Lemma 6.1. Its degree is `8 n + 2`. -/
def roundedV (n : ℕ) (x : ℝ) : ℝ := F n x / F n 1

/-- Its coefficient of `x ^ (2 * (k + 1))`. -/
def roundedVCoeff (n k : ℕ) : ℚ :=
  kernelCoeff n k / ((2 * k + 2) * (2 * k + 1)) / ∑ i ∈ range (4 * n + 1), kernelCoeff n i / ((2 * i + 2) * (2 * i + 1))

theorem sum_roundedVCoeff (n : ℕ) (x : ℝ) : ∑ k ∈ range (4 * n + 1), roundedVCoeff n k * x ^ (2 * (k + 1)) = roundedV n x := by
  simp only [roundedV, roundedVCoeff, F, one_pow, mul_one, sum_div]
  push_cast
  exact sum_congr rfl fun k _ => div_mul_eq_mul_div ..

variable {n : ℕ} {x r : ℝ}

theorem abs_roundedV_le (n : ℕ) (h : |x| ≤ 1) : |roundedV n x| ≤ |x| := by
  rw [roundedV, abs_of_nonneg (div_nonneg (F_nonneg ..) (F_nonneg ..))]
  exact div_le_of_le_mul₀ (F_nonneg ..) (abs_nonneg x) (by simpa only [mul_one, F_abs] using le_chord n (abs_nonneg x) h 1)

/-- Inequality (6.2): away from the corner, the tangent at 1 is a good lower bound. -/
theorem line_le_roundedV (large : (224 : ℝ) ≤ n + 1) (h1 : x ≤ 1) : x - 32 / (n + 1) * (1 - x) ≤ roundedV n x := by
  have d0 : (0 : ℝ) < n + 1 := by positivity
  have moment : G n 1 - F n 1 ≤ 32 / (n + 1) * F n 1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    linarith [le_F_one n large, mul_le_mul_of_nonneg_right (G_sub_F_le n) d0.le]
  rw [roundedV, le_div_iff₀ ((le_F_one n large).trans_lt' (by positivity))]
  linarith [tangent_le n 1 x, mul_le_mul_of_nonneg_right moment (sub_nonneg.2 h1)]

/-- Inequality (6.3): in the corner, the polynomial is a steep parabola. -/
theorem parabola_le_roundedV (large : (224 : ℝ) ≤ n + 1) (h0 : 0 ≤ x) (near : (n + 1) * x ≤ 64) :
    (n + 1) / 3584 * x ^ 2 ≤ roundedV n x := by
  have top : F n 1 ≤ 4 * (n + 1) ^ 3 := by linarith [tangent_le n 1 0, F_zero n, G_one_le n]
  rw [roundedV, le_div_iff₀ ((le_F_one n large).trans_lt' (by positivity))]
  linarith [le_F n (x := 1 / 64 * x) (by linarith) (by linarith), le_chord n (c := 1 / 64) (by norm_num) (by norm_num) x,
    mul_le_mul_of_nonneg_left top (show 0 ≤ (n + 1) / 3584 * x ^ 2 by positivity)]

/-- The two bounds in one. -/
theorem le_roundedV (one : 1 ≤ r) (degree : 4096 * r ≤ n) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    r * x ^ 2 / (1 - x + r * x) ≤ roundedV n x := by
  have denominator : 1 ≤ 1 - x + r * x := by linarith [le_mul_of_one_le_left h0 one]
  rcases le_total ((n + 1) * x) 64 with near | far
  · refine le_trans ?_ (parabola_le_roundedV (by linarith) h0 near)
    exact (div_le_self (mul_nonneg (by linarith) (sq_nonneg x)) denominator).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x))
  · refine le_trans ?_ (line_le_roundedV (by linarith) h1)
    have small : 32 / (n + 1) * (1 - x + r * x) ≤ x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right degree h0, le_mul_of_one_le_left h0 one]
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_right small (sub_nonneg.2 h1)]

/-- **Lemma 6.1.** A degree of order `R + 1` brings `f(α)` above `β`. -/
theorem le_roundedV_of_R_le {α β : ℝ} (β0 : 0 ≤ β) (gap : β < α) (α1 : α ≤ 1) (degree : 8192 * (R α β + 1) ≤ n) :
    β + (α - β) ^ 2 / 2 ≤ roundedV n α := by
  have α0 : 0 < α := β0.trans_lt gap
  have γ0 : 0 < α - β := sub_pos.2 gap
  have R0 := R_nonneg β0 gap α1
  have formula : R α β * (α * (α - β)) = β * (1 - α) := div_mul_cancel₀ _ (mul_pos α0 γ0).ne'
  refine le_trans ?_ (le_roundedV (r := 2 * R α β + 1) (by linarith) (by linarith) α0.le α1)
  have low : 0 < 1 - α + (2 * R α β + 1) * α := by linarith [mul_nonneg R0 α0.le]
  have high : 1 - α + (2 * R α β + 1) * α ≤ 2 * R α β + 2 := by linarith [mul_le_of_le_one_right R0 α1]
  rw [le_div_iff₀ low]
  linarith [mul_le_mul (mul_le_mul_of_nonneg_right (sub_le_self α β0) γ0.le) high low.le (mul_pos α0 γ0).le]

/-! ## Jensen's inequality, (6.1) -/

variable {Y : Type} (P : F2 → Law Y)

theorem ex_roundedV_le (n : ℕ) : (bias P).ex (roundedV n) ≤ statDist (P 0) (P 1) :=
  (ex_bias_le P fun _ h => (le_abs_self _).trans (abs_roundedV_le n h)).trans (statDist_eq_ex_abs P).ge

theorem le_ex_roundedV (n : ℕ) {α : ℝ} (α0 : 0 ≤ α) (far : α ≤ statDist (P 0) (P 1)) :
    roundedV n α ≤ (bias P).ex (roundedV n) := by
  have above := ex_bias_le P (f := fun θ => G n α * |θ| + (F n α - G n α * α)) (g := F n) fun θ _ => by
    linarith [tangent_le n α |θ|, F_abs n θ]
  rw [ex_bias_line] at above
  unfold roundedV
  rw [Law.ex_div_const]
  exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left far (G_nonneg n α0)]) (F_nonneg ..)

end StatisticalDifference
