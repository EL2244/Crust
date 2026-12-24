import DelsarteLimit.Contours.Jets
import DelsarteLimit.Contours.Paths

/-! # Cauchy's formula on the ring

Divide an admissible function by `q² - s²`. A path to the cut now gives one of two values, according to the side of
the pole `s` on which it starts, and they differ by the residue. -/

noncomputable section

open Set Metric Real Filter Topology

namespace DelsarteLimit

variable {σ ρ s a b y η K : ℝ} {f : ℂ → ℂ} {q : ℂ}

theorem mul_le_norm_sq_sub_sq (hq : q ∈ quarter) (s : ℝ) : s * ‖q - s‖ ≤ ‖q ^ 2 - s ^ 2‖ := by
  rw [sq_sub_sq, norm_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (by simpa using hq.1) (Complex.re_le_norm _)) (norm_nonneg _)

theorem sq_sub_sq_ne_zero (hs : 0 < s) (out : s ∉ Icc a b) (hq : q ∈ region a b) : q ^ 2 - s ^ 2 ≠ 0 :=
  norm_pos_iff.1 ((mul_pos hs (norm_pos_iff.2 (sub_ne_zero.2 (by rintro rfl; exact out (hq.2 rfl))))).trans_le
    (mul_le_norm_sq_sub_sq hq.1 s))

/-- At a distance `η` from the pole, the division costs only a constant factor. -/
theorem norm_div_sq_sub_sq_le (hq : q ∈ quarter) (hs : 0 < s) (hη : 0 < η) (far : η ≤ ‖q - s‖) (h : ‖f q‖ ≤ K) :
    ‖f q / (q ^ 2 - s ^ 2)‖ ≤ K / (s * η) := by
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans h) h (mul_pos hs hη)
    ((mul_le_mul_of_nonneg_left far hs.le).trans (mul_le_norm_sq_sub_sq hq s))

theorem continuousOn_div_sq_sub_sq (hf : ContinuousOn f quarter) (hs : 0 < s) (out : s ∉ Icc a b) :
    ContinuousOn (fun q => f q / (q ^ 2 - s ^ 2)) (region a b) :=
  (hf.mono fun _ (h : _ ∈ region a b) => h.1).div₀ (by fun_prop) fun _ => sq_sub_sq_ne_zero hs out

/-- After the division, paths may still start in any interval that avoids the pole. -/
theorem Admissible.integrand_pole (hf : Admissible σ ρ f) (hρ : 0 < ρ) (hs : 0 < s) (out : s ∉ Icc a b) :
    Integrand σ a b fun q => f q / (q ^ 2 - s ^ 2) where
  continuousOn := continuousOn_div_sq_sub_sq hf.continuousOn hs out
  differentiableOn := (hf.integrand hρ).differentiableOn.fun_div (by fun_prop)
    fun _ h => sq_sub_sq_ne_zero hs out (openQuarter_subset_region h)
  im_real q hq h := by simp [Complex.div_im, sq, h, (hf.integrand hρ).im_real q (mem_region_unit hq.1) h]
  re_cut q hq := by simp [Complex.div_re, sq, hq.1, hf.re_cut q hq]

/-- What is left of `f q / (q² - s²)` when we subtract the multiple of `2 q / (q² - s²)` that has the same pole. -/
def withoutPole (f : ℂ → ℂ) (s : ℝ) (q : ℂ) : ℂ := (dslope f s q - f s / s) / (q + s)

/-- A primitive of `2 q / (q² - s²)`. The factor `-i` keeps the quarter disc clear of the logarithm's branch cut. -/
def poleLog (s : ℝ) (q : ℂ) : ℂ := Complex.log (-Complex.I * (q ^ 2 - s ^ 2))

theorem hasDerivAt_poleLog (f : ℂ → ℂ) (hs : 0 < s) (out : s ∉ Icc a b) (hq : q ∈ region a b) :
    HasDerivAt (fun q => f s / (2 * s) * poleLog s q) (f q / (q ^ 2 - s ^ 2) - withoutPole f s q) q := by
  have ne := sq_sub_sq_ne_zero hs out hq
  have slit : -Complex.I * (q ^ 2 - s ^ 2) ∈ Complex.slitPlane := by
    have re : 0 ≤ (-Complex.I * (q ^ 2 - s ^ 2)).re := by simp [sq]; nlinarith [hq.1.1, hq.1.2.1]
    exact re.lt_or_eq.imp id fun e im => mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) ne (Complex.ext e.symm im)
  refine ((((((hasDerivAt_id' q).fun_pow 2).sub_const _).const_mul _).clog slit).const_mul _).congr_deriv ?_
  rw [mul_div_mul_left _ _ (neg_ne_zero.2 Complex.I_ne_zero), withoutPole,
    show f q = f s + (q - s) * dslope f s q from eq_add_of_sub_eq' (sub_smul_dslope f s q).symm]
  rw [sq_sub_sq] at ne ⊢
  have := left_ne_zero_of_mul ne
  have := right_ne_zero_of_mul ne
  have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  push_cast
  field_simp
  ring

/-- On the real axis, the imaginary part of the primitive jumps from `π / 2` to `-π / 2` at the pole. -/
theorem im_poleLog (e : Edge) (hs : 0 < s) (hy : 0 ≤ y) (side : e.dir * s < e.dir * y) :
    (poleLog s y).im = -e.dir * (π / 2) := by
  rw [poleLog, Complex.log_im]
  cases e <;> simp only [Edge.dir] at side ⊢
  · rw [show -Complex.I * (y ^ 2 - s ^ 2) = (y ^ 2 - s ^ 2 : ℝ) * -Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (by nlinarith), Complex.arg_neg_I, neg_one_mul]
  · rw [show -Complex.I * (y ^ 2 - s ^ 2) = (s ^ 2 - y ^ 2 : ℝ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (by nlinarith), Complex.arg_I, neg_neg, one_mul]

theorem add_ofReal_ne_zero (hq : q ∈ quarter) (hs : 0 < s) : q + s ≠ 0 :=
  Complex.ne_zero_of_re_pos (add_pos_of_nonneg_of_pos hq.1 hs)

namespace Admissible

variable (hf : Admissible σ ρ f)
include hf

theorem continuousOn_withoutPole (hs : s ∈ Ioo 0 1) : ContinuousOn (withoutPole f s) (region a b) := by
  have slope : ContinuousOn (dslope f s) quarter := fun q hq => by
    rcases eq_or_ne q s with rfl | ne
    · exact (continuousAt_dslope_same.2
        (hf.differentiableAt (halfDisc_subset (ofReal_mem_halfDisc hs)))).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne ne).2 (hf.continuousOn q hq)
  have : ContinuousOn (withoutPole f s) quarter :=
    (slope.fun_sub continuousOn_const).div₀ (by fun_prop) fun _ hq => add_ofReal_ne_zero hq hs.1
  exact this.mono fun _ hq => hq.1

theorem im_withoutPole (hρ : 0 < ρ) (hs : s ∈ Ioo 0 1) (hy : y ∈ Icc 0 1) : (withoutPole f s y).im = 0 := by
  have mem : (s : ℂ) ∈ extendedHalfDisc ρ := halfDisc_subset (ofReal_mem_halfDisc hs)
  have slope : (dslope f s y).im = 0 := by
    by_cases eq : (y : ℂ) = s
    · rw [eq, dslope_same, ← iteratedDeriv_one]
      exact im_iteratedDeriv hf.differentiableOn isOpen_extendedHalfDisc hf.im_eq_zero 1 s mem
    · simp [dslope_of_ne _ eq, slope_def_field, Complex.div_im, hf.im_eq_zero s mem,
        hf.im_eq_zero y (ofReal_mem_extendedHalfDisc hρ hy)]
  simp [withoutPole, Complex.div_im, slope, hf.im_eq_zero s mem]

/-- Once the pole is subtracted, a path may start at any real point. -/
theorem fluxFrom_withoutPole (hρ : 0 < ρ) (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Ioo 0 1) (hy : y ∈ Icc 0 1) :
    fluxFrom σ (withoutPole f s) y = flux σ (withoutPole f s) := by
  have holomorphic : DifferentiableOn ℂ (withoutPole f s) openQuarter :=
    (((hf.integrand hρ).differentiableOn.dslope isOpen_openQuarter s).sub_const _).fun_div (by fun_prop)
      fun _ hq => add_ofReal_ne_zero (openQuarter_subset_quarter hq) hs.1
  have zero : (0 : ℂ) ∈ region 0 1 := ofReal_mem_region (x := 0) (by simp) (by simp)
  have start := ofReal_mem_region hy hy
  have real : (segmentIntegral (withoutPole f s) 0 y).im = 0 :=
    im_segmentIntegral_ofReal (x := 0) convex_region (fun _ ht => hf.im_withoutPole hρ hs (ht.2 rfl)) zero start
  rw [flux, ← segmentIntegral_add_region (hf.continuousOn_withoutPole hs) holomorphic zero start (tip_mem_region hσ),
    Complex.add_im, real, zero_add, fluxFrom]

/-- So the integral with the pole depends on its starting point only through the logarithm. -/
theorem exists_fluxFrom_pole (hρ : 0 < ρ) (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Ioo 0 1) : ∃ c, ∀ y ∈ Icc (0 : ℝ) 1, y ≠ s →
    fluxFrom σ (fun q => f q / (q ^ 2 - s ^ 2)) y = c - (f s).re / (2 * s) * (poleLog s y).im := by
  refine ⟨flux σ (withoutPole f s) + (f s).re / (2 * s) * (poleLog s (σ * Complex.I)).im, fun y hy ne => ?_⟩
  have out : s ∉ Icc y y := fun h => ne (le_antisymm h.1 h.2)
  have start := ofReal_mem_region hy (left_mem_Icc.2 le_rfl)
  have cont₁ := continuousOn_div_sq_sub_sq hf.continuousOn hs.1 out
  have cont₂ := hf.continuousOn_withoutPole (a := y) (b := y) hs
  have residue : f s / (2 * s) = ((f s).re / (2 * s) : ℝ) := by
    push_cast
    rw [hf.ofReal_re hρ (Ioo_subset_Icc_self hs)]
  have primitive := congrArg Complex.im <|
    segmentIntegral.eq_sub (f := fun q => f q / (q ^ 2 - s ^ 2) - withoutPole f s q) convex_region (cont₁.sub cont₂)
      (fun _ => hasDerivAt_poleLog f hs.1 out) start (tip_mem_region hσ)
  rw [segmentIntegral.sub convex_region cont₁ cont₂ start (tip_mem_region hσ), residue] at primitive
  simp only [Complex.sub_im, Complex.im_ofReal_mul] at primitive
  rw [← hf.fluxFrom_withoutPole hρ hσ hs hy, fluxFrom, fluxFrom]
  linarith

/-- Each part of Cauchy's formula is an integral along any path that starts between the pole and that part's edge. -/
theorem cauchyPart_eq (hρ : 0 < ρ) (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Ioo 0 1) (e : Edge) (hy : y ∈ Icc 0 1)
    (side : e.dir * s < e.dir * y) :
    cauchyPart σ s f e = e.dir * (2 * s / π) * fluxFrom σ (fun q => f q / (q ^ 2 - s ^ 2)) y := by
  obtain ⟨c, hc⟩ := hf.exists_fluxFrom_pole hρ hσ hs
  have s₀ := hs.1
  have zero : flux σ (fun q => f q / (q ^ 2 - s ^ 2)) = _ := hc 0 (by simp) s₀.ne
  rw [im_poleLog .outer s₀ le_rfl (by simpa [Edge.dir] using s₀)] at zero
  rw [hc y hy (by rintro rfl; exact lt_irrefl _ side), im_poleLog e s₀ hy.1 side]
  have residue : (f s).re = 2 * s / π * ((f s).re / (2 * s) * π) := by field_simp
  cases e <;> simp only [cauchyPart, zero, Edge.dir] <;> linarith

theorem abs_cauchyPart_le (hρ : 0 < ρ) (hσ : σ ∈ Ioc 0 1) (hs : s ∈ Ioo 0 1) (e : Edge) (hy : y ∈ Icc 0 1)
    (side : e.dir * s < e.dir * y) : |cauchyPart σ s f e| ≤ |fluxFrom σ (fun q => f q / (q ^ 2 - s ^ 2)) y| := by
  have s₀ := hs.1
  rw [hf.cauchyPart_eq hρ hσ hs e hy side, abs_mul, abs_mul, show |e.dir| = 1 by cases e <;> simp [Edge.dir], one_mul,
    abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pi_pos).2 (by linarith [two_le_pi, hs.2]))

end Admissible

end DelsarteLimit
