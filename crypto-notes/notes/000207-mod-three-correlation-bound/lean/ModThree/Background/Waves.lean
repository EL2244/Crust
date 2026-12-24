import ModThree.Background.Cube
import Shared.Probability.Fourier.CharacterSums

/-! # The function `e(t)`, the mean of a wave, and blending two frequencies -/

noncomputable section

namespace ModThree

open Finset Real
open scoped BigOperators

variable {ι Ω : Type}

theorem e_eq_exp (t : ℝ) : e t = Complex.exp (2 * π * Complex.I * t) := by
  simp [e, fourierChar_apply, mul_right_comm _ Complex.I]

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by simp [e, AddChar.map_add_eq_mul]
@[simp] theorem e_zero : e 0 = 1 := by simp [e]
@[simp] theorem norm_e (t : ℝ) : ‖e t‖ = 1 := Circle.norm_coe _

theorem e_congr {s t : ℝ} (j : ℤ) (h : s = t + j) : e s = e t := by
  rw [h, e_add, e_eq_exp j, mul_comm _ ((j : ℝ) : ℂ), Complex.ofReal_intCast, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem e_sum (s : Finset ι) (t : ι → ℝ) : e (∑ i ∈ s, t i) = ∏ i ∈ s, e (t i) := by
  simp [e_eq_exp, mul_sum, Complex.exp_sum]

theorem e_div_two (t : ℝ) : e (t / 2) = (cos (π * t) : ℝ) + (sin (π * t) : ℝ) * Complex.I := by
  rw [← Complex.exp_ofReal_mul_I, e, fourierChar_apply]
  ring_nf

theorem e_half : e (1 / 2) = -1 := by rw [e_div_two]; simp

theorem e_natCast_div_two (w : ℕ) : e (w / 2) = (-1) ^ w := by
  rw [← e_half, e, e, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one_div]

/-- A wave of frequency `-1 / 2D` changes sign whenever its argument grows by `D`. -/
theorem e_flips {D : ℝ} (nonzero : D ≠ 0) (w : ℝ) : e (-(w + D) / (2 * D)) = -e (-w / (2 * D)) := by
  rw [← mul_neg_one (e _), ← e_half, ← e_add]
  exact e_congr (-1) (by push_cast; field)

theorem stdAddChar_intCast {N : ℕ} [NeZero N] (j : ℤ) : ZMod.stdAddChar (j : ZMod N) = e (j / N) := by
  simp [ZMod.stdAddChar_coe, e_eq_exp, mul_div_assoc]

theorem stdAddChar_two (a : ZMod 2) : ZMod.stdAddChar a = (bitSign a : ℝ) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  · simp
  · simpa [← e_half] using stdAddChar_intCast (N := 2) 1

theorem norm_e_sub_one (t : ℝ) : ‖e t - 1‖ = 2 * |sin (π * t)| := by
  rw [e, fourierChar_apply, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
  simp [mul_assoc]

theorem norm_e_add_one (t : ℝ) : ‖e t + 1‖ = 2 * |cos (π * t)| := by
  have := norm_e_sub_one (t + 1 / 2)
  rwa [e_add, e_half, mul_add, mul_one_div, sin_add_pi_div_two, mul_neg_one, ← neg_add', norm_neg] at this

/-- The bits are independent, and each multiplies the mean of a wave by `|cos πθ|`. -/
theorem norm_mean_wave [Fintype ι] [DecidableEq ι] (θ : ℝ) :
    ‖𝔼 x : ι → Bool, e (θ * weight x)‖ = |cos (π * θ)| ^ Fintype.card ι := by
  simp only [cast_weight, mul_sum, e_sum]
  rw [expect_prod fun b => e (θ * bit b), norm_pow, Fintype.expect_eq_sum_div_card]
  simp [norm_e_add_one]

theorem correlation_eq [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → ZMod 2) (θ : ℝ) :
    correlation P θ = ‖𝔼 x, bitSign (P x) * e (θ * weight x)‖ := by simp [correlation, ← neg_one_pow_val]

theorem cos_pi_mul_pos {δ : ℝ} (h : |δ| < 1 / 2) : 0 < cos (π * δ) := by
  obtain ⟨low, high⟩ := abs_lt.1 h
  exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

/-! ## Blending -/

variable {φ δ h : ℝ}

/-- On one bit, the frequency `φ + δ` is a blend of the frequencies `φ ± h`, with coefficients whose absolute values add
up to `cos πδ / cos πh`. -/
theorem exists_blend (φ : ℝ) (pos : 0 < h) (lt : h < 1 / 2) (between : |δ| ≤ h) : ∃ a : Bool → ℂ,
    ∑ s, ‖a s‖ = cos (π * δ) / cos (π * h) ∧ ∀ b, e ((φ + δ) * bit b) = ∑ s, a s * e ((φ + sign s * h) * bit b) := by
  obtain ⟨low, high⟩ := abs_le.1 between
  have cos_pos : 0 < cos (π * h) := cos_pi_mul_pos (by rwa [abs_of_pos pos])
  have sin_pos : 0 < sin (π * h) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos pos) (by nlinarith [pi_pos])
  obtain ⟨a, nonneg, sum, difference⟩ : ∃ a : Bool → ℝ, (∀ s, 0 ≤ a s) ∧
      (a false + a true) * cos (π * h) = cos (π * δ) ∧ (a false - a true) * sin (π * h) = sin (π * δ) := by
    refine ⟨fun s => sin (π * (h + sign s * δ)) / (2 * sin (π * h) * cos (π * h)), fun s => ?_, ?_, ?_⟩
    · exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by cases s <;> simp <;> linarith))
        (mul_le_of_le_one_right pi_pos.le (by cases s <;> simp <;> linarith))) (by positivity)
    all_goals
      simp only [sign_false, sign_true, one_mul, neg_one_mul, mul_add, mul_neg, sin_add, sin_neg, cos_neg]
      field_simp
      ring
  have centred (b : Bool) : e (sign b * δ / 2) = ∑ s, a s * e (sign b * (sign s * h) / 2) := by
    cases b <;>
    · simp only [Fintype.sum_bool, e_div_two, sign_false, sign_true, one_mul, neg_one_mul, mul_neg, sin_neg, cos_neg,
        ← sum, ← difference, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
      ring
  refine ⟨fun s => a s * e ((δ - sign s * h) / 2), ?_, fun b => ?_⟩
  · simp [abs_of_nonneg (nonneg _), ← sum, cos_pos.ne', add_comm]
  · rw [show (φ + δ) * bit b = sign (!b) * δ / 2 + (φ * bit b + δ / 2) by cases b <;> simp <;> ring, e_add, centred, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [mul_assoc, ← e_add]
    congr 2
    cases b <;> simp <;> ring

/-- **Blending.** Suppose that `g` has correlation at most `M` with every wave in the bits `f i` that has one of the
frequencies `φ ± h` on each bit. Then at the frequency `φ + δ` in between, each bit costs a factor `cos πδ / cos πh`. -/
theorem blending [Fintype ι] [Fintype Ω] (g : Ω → ℂ) (f : ι → Ω → Bool) {M : ℝ} (pos : 0 < h) (lt : h < 1 / 2)
    (between : |δ| ≤ h) (ends : ∀ s : ι → Bool, ‖𝔼 x, g x * e (∑ i, (φ + sign (s i) * h) * bit (f i x))‖ ≤ M) :
    ‖𝔼 x, g x * e (∑ i, (φ + δ) * bit (f i x))‖ ≤ (cos (π * δ) / cos (π * h)) ^ Fintype.card ι * M := by
  classical
  obtain ⟨a, total, blend⟩ := exists_blend φ pos lt between
  refine (norm_expect_le_of_eq_sum univ (fun s : ι → Bool => ∏ i, a (s i)) _ (fun x => ?_) fun s _ => ends s).trans_eq ?_
  · simp only [e_sum, blend, Fintype.prod_sum, mul_sum, prod_mul_distrib, mul_left_comm (g x)]
  · rw [← total, ← card_univ, ← prod_const, Fintype.prod_sum]
    simp only [norm_prod]

end ModThree
