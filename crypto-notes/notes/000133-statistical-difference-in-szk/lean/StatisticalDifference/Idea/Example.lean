import StatisticalDifference.Idea.Bias
import StatisticalDifference.Statements
import Shared.LinearAlgebra.Numerical

/-!
# A reduction for 0.6 and 0.4 (Section 2.3)

The graph of `35 φ(x/2) - 4 φ(x)` is nearly a V: it lies between `3.54 |x| - 0.94` and `2.75 |x|`. In its series every term after
the parabola is negative, so it is bounded on both sides by polynomials. The tactic `numerical` evaluates their coefficients by
interval arithmetic in the kernel.
-/

noncomputable section
namespace StatisticalDifference
open Finset

namespace Example
variable {x : ℝ}

/-- The function whose average is `35 I_{1/2} - 4 I_1`. -/
def f (x : ℝ) : ℝ := 35 * φ (1 / 2 * x) - 4 * φ x

/-- Its coefficient of `x ^ (2 * k)`. -/
def d (k : ℕ) : ℝ := φCoeff k * (35 / 4 ^ k - 4)

theorem f_abs (x : ℝ) : f |x| = f x := by rcases abs_choice x with h | h <;> simp only [h, f, mul_neg, φ_neg]

theorem hasSum_f (h : |x| ≤ 1) : HasSum (fun k => d k * x ^ (2 * k)) (f x) := by
  refine (((hasSum_φ (abs_mul_le_one (x := 1 / 2) (abs_le.2 (by norm_num)) h)).mul_left 35).sub
    ((hasSum_φ h).mul_left 4)).congr_fun fun k => ?_
  rw [d, mul_pow, pow_mul (1 / 2), show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_pow, one_pow]
  generalize (4 : ℝ) ^ k = p, x ^ (2 * k) = y
  ring

theorem d_nonpos {k : ℕ} (h : 2 ≤ k) : d k ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (φCoeff_nonneg k) (sub_nonpos.2 ((div_le_iff₀ (by positivity)).2 ?_))
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h]

/-- From below, replace every power beyond the eighth by the eighth. -/
theorem line_le_f (h0 : 0 ≤ x) (h1 : x ≤ 1) : 3.54 * x - 0.94 ≤ f x := by
  have tail := hasSum_le (fun k => mul_le_mul_of_nonpos_left (pow_le_pow_of_le_one h0 h1 (by omega : 8 ≤ 2 * (k + 4)))
    (d_nonpos (by omega : 2 ≤ k + 4)))
    (((hasSum_nat_add_iff' 4).2 (by simpa using hasSum_f abs_one.le : HasSum d (f 1))).mul_right (x ^ 8))
    ((hasSum_nat_add_iff' 4).2 (hasSum_f ((abs_of_nonneg h0).trans_le h1)))
  simp only [sum_range_succ, sum_range_zero, show d 0 = 0 by simp [d], zero_mul, zero_add, Nat.reduceMul] at tail
  have term {a b : ℝ} (le : a ≤ b) (n : ℕ) := mul_le_mul_of_nonneg_right le (pow_nonneg h0 n)
  have polynomial : 3.4264 * x ^ 2 - 0.218 * x ^ 4 - 0.1661 * x ^ 6 - 0.4372 * x ^ 8 ≤ f x := by
    linarith [term (by numerical : 3.4264 ≤ d 1) 2, term (by numerical : -0.218 ≤ d 2) 4, term (by numerical : -0.1661 ≤ d 3) 6,
      term (by rw [f, φ_one]; numerical : -0.4372 ≤ f 1 - (d 1 + d 2 + d 3)) 8]
  -- The line nearly touches this polynomial at 0.55 and at 1.
  have touch (a : ℝ) (n : ℕ) := mul_nonneg (mul_nonneg (sq_nonneg (x - a)) (sub_nonneg.2 h1)) (pow_nonneg h0 n)
  clear tail
  linarith [touch 0.55 0, touch 0.55 1, touch 0.55 2, touch 0.55 3, touch 0.55 4, touch 0.55 5, touch 0.56 0,
    sq_nonneg (x - 0.55)]

/-- From above, keep thirty of the negative terms, and in `f x / x` replace each of them by its tangent at 0.943. -/
theorem f_le_line (h0 : 0 ≤ x) (h1 : x ≤ 1) : f x ≤ 2.75 * x := by
  have tangent {a : ℝ} (a0 : 0 ≤ a) (n : ℕ) : (n + 1) * a ^ n * x - n * a ^ (n + 1) ≤ x ^ (n + 1) := by
    have := (convexOn_pow (𝕜 := ℝ) (n + 1)).tangent_le (hasDerivAt_pow (n + 1) a) a0 h0
    simp only [Nat.add_sub_cancel, Nat.cast_add_one, pow_succ a] at this ⊢
    linarith
  let A (k : ℕ) : ℝ := d (k + 2) * ((2 * k + 3) * 0.943 ^ (2 * k + 2))
  let B (k : ℕ) : ℝ := -d (k + 2) * ((2 * k + 2) * 0.943 ^ (2 * k + 3))
  have each (k : ℕ) : -(A k * x + B k) * x ≤ -(d (k + 2) * x ^ (2 * (k + 2))) := by
    have := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right (tangent (a := 0.943) (by norm_num) (2 * k + 2)) h0)
      (d_nonpos (Nat.le_add_left 2 k))
    rw [← pow_succ, show 2 * k + 2 + 1 + 1 = 2 * (k + 2) by omega] at this
    push_cast at this
    simp only [A, B]
    linarith
  have head := (sum_le_sum fun k _ => each k).trans <| sum_le_hasSum (range 30)
    (fun k _ => neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (d_nonpos (Nat.le_add_left 2 k)) (pow_nonneg h0 _)))
    ((hasSum_nat_add_iff' 2).2 (hasSum_f ((abs_of_nonneg h0).trans_le h1))).neg
  rw [show ∑ k ∈ range 2, d k * x ^ (2 * k) = d 1 * x ^ 2 by simp [sum_range_succ, d], ← sum_mul, sum_neg_distrib,
    sum_add_distrib, ← sum_mul] at head
  have atZero : ∑ k ∈ range 30, B k ≤ 2.75 := by simp only [B]; numerical
  have atOne : d 1 + ∑ k ∈ range 30, A k + ∑ k ∈ range 30, B k ≤ 2.75 := by simp only [A, B]; numerical
  linarith [mul_le_mul_of_nonneg_right atZero (mul_nonneg h0 (sub_nonneg.2 h1)), mul_le_mul_of_nonneg_right atOne (sq_nonneg x)]

end Example

theorem two_informations : TwoInformations := fun Y P => by
  have value : 35 * information P (1 / 2) - 4 * information P 1 = (bias P).ex Example.f := by
    rw [information_eq_ex_φ P (abs_le.2 (by norm_num)), information_eq_ex_φ P abs_one.le]
    unfold Example.f
    simp only [Law.ex_sub, Law.ex_const_mul, one_mul]
  have below := ex_bias_le P (f := fun x => 3.54 * |x| + -0.94) (g := Example.f) fun x h => by
    linarith [Example.line_le_f (abs_nonneg x) h, Example.f_abs x]
  have above := ex_bias_le P (f := Example.f) (g := fun x => 2.75 * |x| + 0) fun x h => by
    linarith [Example.f_le_line (abs_nonneg x) h, Example.f_abs x]
  rw [ex_bias_line] at below above
  exact ⟨fun far => by linarith, fun near => by linarith⟩

end StatisticalDifference
