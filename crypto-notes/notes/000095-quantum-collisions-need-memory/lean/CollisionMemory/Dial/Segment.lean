import CollisionMemory.Dial.RealAxis
import CollisionMemory.Analysis.Bernstein

/-!
# What one segment adds (Lemma 6.13, Step 4, and Lemma 10.10)

Suppose that the matrix element of a segment is at most `exp m` on an ellipse of radius about `b`. This bound can be very
crude. Together with the bound on the real axis, it shows that the segment adds only about `m / b` to the slope.
-/

noncomputable section
namespace CollisionMemory.Dial
open Matrix Shared.Quantum Finset ComplexConjugate
variable {I L O E : Type} [Finite I] [Fintype L] [DecidableEq L] [Fintype O] [Fintype E]

/-- The segment `U` follows the past `G`. Its matrix element is at most `exp m` for `θ` on an ellipse, when the other two
settings have the tiny modulus `exp (-lam)`. -/
structure BoundedSegment (dial : Dial I) (U : I → Matrix O L ℂ) (G : I → Ket (L × E)) (b ϱ m lam : ℝ) : Prop where
  isometry : ∀ f, IsIsometry (U f)
  b_pos : 0 < b
  two_le : 2 ≤ ϱ
  le_three : ϱ ≤ 3
  m_nonneg : 0 ≤ m
  lam_nonneg : 0 ≤ lam
  crude : ∀ θ ∈ ellipse b ϱ, ∀ β α : ℂ, ‖β‖ = Real.exp (-lam) → ‖α‖ = Real.exp (-lam) →
    ‖dial.matrixElement (extend U G) U G β θ α‖ ≤ Real.exp m

theorem one_le_pow_div_factorial {x : ℝ} {k : ℕ} (h : k ≤ x) : 1 ≤ x ^ k / k.factorial :=
  (one_le_div (Nat.cast_pos.2 k.factorial_pos)).2
    (le_trans (by exact_mod_cast k.factorial_le_pow) (pow_le_pow_left₀ k.cast_nonneg h k))

theorem add_pow_div_factorial (x y : ℝ) (k : ℕ) :
    (x + y) ^ k / k.factorial = ∑ i ∈ range (k + 1), x ^ i / i.factorial * (y ^ (k - i) / (k - i).factorial) := by
  have ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [add_pow, sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.1 hi)), div_eq_iff (ne k)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

namespace BoundedSegment
variable {dial : Dial I} {U : I → Matrix O L ℂ} {G : I → Ket (L × E)} {b ϱ m lam : ℝ}
variable (h : dial.BoundedSegment U G b ϱ m lam)
include h

/-- Bernstein's inequality for the function `p_ki`. Cauchy's estimate in `β` and `α` costs `lam` for each order. -/
theorem norm_taylorCoeff_le {k i : ℕ} {Z m' : ℝ} (one_le : 1 ≤ Z)
    (hZ : dial.coeffNorm (extend U G) k * dial.coeffNorm G i ≤ Z) (j : ℕ) (hm : m + (k + i) * lam + 11 + 4 * j ≤ m') :
    ‖taylorCoeff j (dial.segmentCoeff (extend U G) U G k i)‖ ≤ Z * ((slopeRate b ϱ * m') ^ j / j.factorial) := by
  have := h.m_nonneg
  have := h.lam_nonneg
  have := slopeRate_pos h.b_pos h.two_le
  have : 0 ≤ Z := zero_le_one.trans one_le
  refine (bernstein_entire (dial.entire_segmentCoeff _ U G k i) (m := m + (k + i) * lam) h.b_pos h.two_le h.le_three
    (by positivity) (fun θ => (dial.norm_segmentCoeff_le _ G h.isometry k i θ).trans hZ) (fun θ hθ => ?_) j).trans (by gcongr)
  have entire : Entire₂ fun β α => dial.matrixElement (extend U G) U G β θ α :=
    dial.entire_matrixElement _ U G contDiff_fst contDiff_const contDiff_snd
  refine (entire.norm_taylorCoeff₂_le (Real.exp_pos _) (h.crude θ hθ) k i).trans
    (Eq.trans_le ?_ (le_mul_of_one_le_left (Real.exp_pos _).le one_le))
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_sub]
  exact congrArg _ (by ring)

/-- **The coefficients after a segment.** -/
theorem coeffNorm_le {k : ℕ} {x : ℝ} (hx : k ≤ x) (past : ∀ i ≤ k, dial.coeffNorm G i ≤ x ^ i / i.factorial) :
    dial.coeffNorm (extend U G) k ≤ (x + slopeRate b ϱ * (m + 19 + (2 * lam + 4) * k)) ^ k / k.factorial := by
  have := h.m_nonneg
  have := h.lam_nonneg
  have := slopeRate_pos h.b_pos h.two_le
  rcases le_total (dial.coeffNorm (extend U G) k) 1 with small | large
  · exact small.trans (one_le_pow_div_factorial (le_add_of_le_of_nonneg hx (by positivity)))
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le large)
  rw [← sq, coeffNorm_sq, product_rule, add_pow_div_factorial, Finset.mul_sum, Complex.re_sum]
  refine sum_le_sum fun i hi => (Complex.re_le_norm _).trans ?_
  have le : i ≤ k := Nat.le_of_lt_succ (mem_range.1 hi)
  have le' : (i : ℝ) ≤ k := Nat.cast_le.2 le
  rw [← mul_assoc]
  refine h.norm_taylorCoeff_le (one_le_mul_of_one_le_of_one_le large (one_le_pow_div_factorial (le'.trans hx)))
    (mul_le_mul_of_nonneg_left (past i le) (dial.coeffNorm_nonneg _ k)) _ ?_
  linarith [mul_le_mul_of_nonneg_right le' h.lam_nonneg, (Nat.cast_le.2 (k.sub_le i) : ((k - i : ℕ) : ℝ) ≤ k)]

/-- The speed of the unit vector `U[θ] G₀` is determined by the curvature of its inner product `p₀₀` with `G'₀`. This bounds the
slope of `p₁₀` with no use of Cauchy's estimate. -/
theorem curvature (unit : ∀ f, IsState (G f)) (unit' : ∀ f, IsState (extend U G f)) (κ : ℝ) :
    (taylorCoeff 2 (dial.segmentCoeff (extend U G) U G 0 0)).re +
      κ * (taylorCoeff 1 (dial.segmentCoeff (extend U G) U G 1 0)).re ≤ κ ^ 2 * dial.coeffNorm (extend U G) 1 ^ 2 / 2 := by
  have entire := dial.entire_segmentCoeff (extend U G) U G
  have atZero (k : ℕ) : taylorCoeff₂ k 0 (dial.overlap (extend U G) (extend U G)) =
      dial.segmentCoeff (extend U G) U G k 0 0 := by
    simp [product_rule]
  have one : (dial.segmentCoeff (extend U G) U G 0 0 0).re = 1 := by
    rw [← atZero, ← coeffNorm_sq, dial.coeffNorm_zero unit', one_pow]
  -- The vector `U[θ] G₀ - G'₀ - s G'₁` has a nonnegative squared length.
  have square (θ s : ℝ) : (dial.segmentCoeff (extend U G) U G 0 0 θ).re + s * ((dial.segmentCoeff (extend U G) U G 1 0 θ).re -
      (dial.segmentCoeff (extend U G) U G 1 0 0).re) ≤ 1 + s ^ 2 * dial.coeffNorm (extend U G) 1 ^ 2 / 2 := by
    obtain ⟨K, gram, new, mixed, old⟩ := dial.exists_gram (extend U G) G h.isometry θ
    have nonneg := (Complex.nonneg_iff.1 (gram.combination_nonneg ![(0, true), (0, false), (1, false)] ![1, -1, -s])).1
    have symm (p q : ℕ × Bool) : (K p q).re = (K q p).re := by rw [← gram.conj_eq p q, Complex.conj_re]
    simp [Fin.sum_univ_three, symm (0, true) (_, false), symm (0, false) (1, false)] at nonneg
    simp only [new, mixed, old, ← coeffNorm_sq, atZero 1, dial.coeffNorm_zero unit, dial.coeffNorm_zero unit'] at nonneg
    linarith
  have p₀ := entire 0 0
  have p₁ := entire 1 0
  generalize dial.segmentCoeff (extend U G) U G 0 0 = p at *
  generalize dial.segmentCoeff (extend U G) U G 1 0 = q at *
  generalize hc : κ ^ 2 * dial.coeffNorm (extend U G) 1 ^ 2 / 2 = c
  have maximum := re_taylorCoeff_two_nonpos (f := fun θ => p θ + θ ^ 1 * (κ * (q θ - q 0)) - θ ^ 2 * c)
    (by fun_prop) fun θ => by
      simp [sq, one]
      rw [← hc]
      linarith [square θ (κ * θ)]
  rw [taylorCoeff_sub (by fun_prop) (by fun_prop), taylorCoeff_add p₀ (by fun_prop), taylorCoeff_pow_mul (by fun_prop) 1 1,
    taylorCoeff_pow_mul contDiff_const 0 2, taylorCoeff_const_mul, taylorCoeff_sub p₁ contDiff_const] at maximum
  simpa [taylorCoeff_const] using maximum

/-- **A segment adds about `m / b` to the slope.** -/
theorem slope_le (unit : ∀ f, IsState (G f)) (unit' : ∀ f, IsState (extend U G f)) :
    dial.coeffNorm (extend U G) 1 ≤ dial.coeffNorm G 1 + slopeRate b ϱ * (m + 19) := by
  have pos : 0 < slopeRate b ϱ * (m + 19) := mul_pos (slopeRate_pos h.b_pos h.two_le) (by linarith [h.m_nonneg])
  rcases (dial.coeffNorm_nonneg (extend U G) 1).eq_or_lt with zero | steep
  · linarith [dial.coeffNorm_nonneg G 1]
  have split := congrArg Complex.re (dial.product_rule (extend U G) U G 1 1)
  simp only [← coeffNorm_sq, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, taylorCoeff_zero,
    Complex.add_re] at split
  have carried := (Complex.re_le_norm _).trans (dial.norm_segmentCoeff_le (extend U G) G h.isometry 1 1 0)
  have flat := (abs_le.1 ((Complex.abs_re_le_norm _).trans (h.norm_taylorCoeff_le (k := 0) (i := 0) (m' := m + 19) le_rfl
    (by rw [dial.coeffNorm_zero unit, dial.coeffNorm_zero unit', one_mul]) 2 (by push_cast; linarith)))).1
  have added := h.curvature unit unit' (slopeRate b ϱ * (m + 19) / dial.coeffNorm (extend U G) 1)
  rw [Complex.ofReal_zero] at carried
  rw [← mul_pow, div_mul_cancel₀ _ steep.ne'] at added
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at flat
  generalize slopeRate b ϱ * (m + 19) = Υ at *
  have new : (taylorCoeff 1 (dial.segmentCoeff (extend U G) U G 1 0)).re / dial.coeffNorm (extend U G) 1 ≤ Υ :=
    le_of_mul_le_mul_left (by rw [← mul_div_assoc, mul_div_right_comm]; linarith) pos
  exact le_of_mul_le_mul_left (by linarith [(div_le_iff₀ steep).1 new]) steep

end BoundedSegment
end CollisionMemory.Dial
