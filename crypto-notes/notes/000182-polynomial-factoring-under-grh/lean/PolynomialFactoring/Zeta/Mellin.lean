import Mathlib

/-!
# Continuing a Mellin transform past its pole

Let the values of `y` be spread uniformly over the positive reals, and let `θ ≥ 1` exceed `1 / y` by at most `B`. Then

`∫ (θ - 1) y ^ (s - 1) = ∫ (θ - max 1 (1 / y)) y ^ (s - 1) + κ / (s - 1) - κ / s`,

where `κ` is the density of the values, and the integral on the right converges for `0 < s.re`. Everything here is
positive for real `s > 1`, so a single value of the left side bounds both `κ` and that integral.
-/

noncomputable section

namespace PolynomialFactoring

open MeasureTheory ProbabilityTheory Set

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {y h θ : X → ℝ} {κ B σ : ℝ}

/-- The Mellin transform of a nonnegative function is analytic where it converges, and is largest on the real axis. -/
theorem exists_analytic_mellin (hy : Measurable y) (hh : Measurable h) (pos : ∀ᵐ x ∂μ, 0 < y x ∧ 0 ≤ h x)
    (converges : ∀ σ : ℝ, 0 < σ → Integrable (fun x => h x * y x ^ (σ - 1)) μ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧ (∀ σ : ℝ, H σ = (∫ x, h x * y x ^ (σ - 1) ∂μ : ℝ)) ∧
      ∀ s, ‖H s‖ ≤ ∫ x, h x * y x ^ (s.re - 1) ∂μ := by
  let ν := μ.withDensity fun x => .ofReal (h x / y x)
  have density : Measurable fun x => ENNReal.ofReal (h x / y x) := by fun_prop
  have finite : ∀ᵐ x ∂μ, ENNReal.ofReal (h x / y x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have same (σ : ℝ) : (fun x => h x * y x ^ (σ - 1)) =ᵐ[μ]
      fun x => (ENNReal.ofReal (h x / y x)).toReal • Real.exp (σ * Real.log (y x)) := by
    filter_upwards [pos] with x ⟨pos, nonneg⟩
    rw [ENNReal.toReal_ofReal (by positivity), mul_comm σ, ← Real.rpow_def_of_pos pos, Real.rpow_sub_one pos.ne',
      smul_eq_mul]
    ring
  have value (σ : ℝ) : mgf (fun x => Real.log (y x)) ν σ = ∫ x, h x * y x ^ (σ - 1) ∂μ :=
    (integral_withDensity_eq_integral_toReal_smul density finite _).trans (integral_congr_ae (same σ)).symm
  refine ⟨complexMGF (fun x => Real.log (y x)) ν, differentiableOn_complexMGF.mono fun s hs => ?_,
    fun σ => by rw [complexMGF_ofReal, value], fun s => norm_complexMGF_le_mgf.trans_eq (value _)⟩
  refine interior_maximal (t := Ioi 0) (fun σ hσ => ?_) isOpen_Ioi hs
  exact (integrable_withDensity_iff_integrable_smul' density finite).2 ((converges σ hσ).congr (same σ))

/-- The poles come from the values `y ≤ 1`. -/
theorem integral_rpow_of_uniform (hy : Measurable y) (hκ : 0 ≤ κ) (uniform : ∀ t, μ {x | y x ≤ t} = .ofReal (κ * t))
    (hσ : 0 < σ) : ∫ x, (Iic 1).indicator (fun t : ℝ => t ^ (σ - 1)) (y x) ∂μ = κ / σ := by
  have law : ENNReal.ofReal κ • volume.restrict (Ioc (0 : ℝ) 1) = (μ.map y).restrict (Iic 1) := by
    have := (volume.restrict (Ioc (0 : ℝ) 1)).smul_finite (ENNReal.ofReal_ne_top (r := κ))
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      inter_comm, Ioc_inter_Iic, Iic_inter_Iic, Measure.map_apply hy measurableSet_Iic, Real.volume_Ioc, smul_eq_mul,
      ← ENNReal.ofReal_mul hκ, sub_zero, min_comm]
    exact (uniform _).symm
  rw [← integral_map hy.aemeasurable (Measurable.indicator (by fun_prop) measurableSet_Iic).aestronglyMeasurable,
    integral_indicator measurableSet_Iic, ← law, integral_smul_measure, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (.inl (by linarith))]
  simp [hκ, Real.zero_rpow hσ.ne', div_eq_mul_inv]

/-- `Z` continues `(σ - 1) F σ` from the reals above `1` to the right half-plane, and is at most `A · F 4` on a fixed
disc. -/
structure Continues (Z : ℂ → ℂ) (F : ℝ → ℝ) (A : ℝ) : Prop where
  analytic : DifferentiableOn ℂ Z {s | 0 < s.re}
  eq : ∀ σ : ℝ, 1 < σ → Z σ = (σ - 1) * F σ
  le : ∀ s ∈ Metric.ball (2 : ℂ) (3 / 2), ‖Z s‖ ≤ A * F 4

theorem Continues.const_mul {Z : ℂ → ℂ} {F G : ℝ → ℝ} {A a : ℝ} (h : Continues Z F A) (nonneg : 0 ≤ a)
    (eq : ∀ σ, G σ = a * F σ) : Continues (fun s => a * Z s) G A where
  analytic := h.analytic.const_mul _
  eq σ hσ := by rw [h.eq σ hσ, eq, Complex.ofReal_mul, mul_left_comm]
  le s hs := by grw [norm_mul, Complex.norm_of_nonneg nonneg, h.le s hs, eq, mul_left_comm]

theorem Continues.sum {ι : Type} [Fintype ι] {Z : ι → ℂ → ℂ} {F : ι → ℝ → ℝ} {A : ℝ}
    (h : ∀ i, Continues (Z i) (F i) A) : Continues (fun s => ∑ i, Z i s) (fun σ => ∑ i, F i σ) A where
  analytic := .fun_sum fun i _ => (h i).analytic
  eq σ hσ := by simp [(h _).eq σ hσ, Finset.mul_sum]
  le s hs := (norm_sum_le_of_le _ fun i _ => (h i).le s hs).trans (Finset.mul_sum ..).ge

theorem re_mem_of_mem_disc {s : ℂ} (hs : s ∈ Metric.ball (2 : ℂ) (3 / 2)) : 1 / 2 ≤ s.re ∧ s.re ≤ 4 := by
  have : |s.re - 2| < 3 / 2 := (Complex.abs_re_le_norm (s - 2)).trans_lt (mem_ball_iff_norm.1 hs)
  constructor <;> linarith [abs_lt.1 this]

/-- The Mellin transform of `θ - 1` continues past its pole. -/
theorem exists_continues_mellin (hy : Measurable y) (hθ : Measurable θ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (uniform : ∀ t, μ {x | y x ≤ t} = .ofReal (κ * t)) (near : ∀ᵐ x ∂μ, 0 < y x ∧ 1 ≤ θ x ∧ θ x - (y x)⁻¹ ∈ Icc 0 B)
    (converges : ∀ σ : ℝ, 1 < σ → Integrable (fun x => (θ x - 1) * y x ^ (σ - 1)) μ) :
    ∃ Z, Continues Z (fun σ => ∫ x, (θ x - 1) * y x ^ (σ - 1) ∂μ) (72 * B + 27) := by
  let F (σ : ℝ) : ℝ := ∫ x, (θ x - 1) * y x ^ (σ - 1) ∂μ
  let h (x : X) : ℝ := θ x - max 1 (y x)⁻¹
  let low (σ : ℝ) (x : X) : ℝ := (Iic 1).indicator (fun t : ℝ => t ^ (σ - 1)) (y x)
  have low_eq {σ : ℝ} (hσ : 0 < σ) : ∫ x, low σ x ∂μ = κ / σ := integral_rpow_of_uniform hy hκ.le uniform hσ
  have low_int {σ : ℝ} (hσ : 0 < σ) : Integrable (low σ) μ := .of_integral_ne_zero (by rw [low_eq hσ]; positivity)
  have pos : ∀ᵐ x ∂μ, 0 < y x ∧ 0 ≤ h x :=
    near.mono fun x ⟨pos, one, above, _⟩ => ⟨pos, sub_nonneg.2 (max_le one (sub_nonneg.1 above))⟩
  -- The remainder `h` is at most `B` where `y ≤ 1`, and is `θ - 1` elsewhere.
  have dominated {σ τ : ℝ} (le : σ ≤ τ) :
      ∀ᵐ x ∂μ, ‖h x * y x ^ (σ - 1)‖ ≤ B * low σ x + (θ x - 1) * y x ^ (τ - 1) := by
    filter_upwards [near, pos] with x ⟨pos, one, _, below⟩ ⟨_, nonneg⟩
    have := sub_nonneg.2 one
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [low, indicator_apply, mem_Iic]
    split_ifs with small
    · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      exact (sub_le_sub_left (le_max_right _ _) _).trans below
    · rw [mul_zero, zero_add]
      exact mul_le_mul (sub_le_sub_left (le_max_left _ _) _)
        (Real.rpow_le_rpow_of_exponent_le (not_le.1 small).le (by linarith)) (by positivity) this
  have h_int (σ : ℝ) (hσ : 0 < σ) : Integrable (fun x => h x * y x ^ (σ - 1)) μ :=
    (((low_int hσ).const_mul B).add (converges (σ + 1) (by linarith))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (dominated (by linarith))
  have split {σ : ℝ} (hσ : 1 < σ) : F σ + κ / σ = ∫ x, h x * y x ^ (σ - 1) ∂μ + κ / (σ - 1) := by
    have h₀ := one_pos.trans hσ
    have h₁ := sub_pos.2 hσ
    rw [← low_eq h₀, ← low_eq h₁, ← integral_add (h_int σ h₀) (low_int h₁)]
    refine (integral_add (converges σ hσ) (low_int h₀)).symm.trans (integral_congr_ae (pos.mono fun x ⟨pos, _⟩ => ?_))
    simp only [h, low, indicator_apply, mem_Iic, max_def, one_le_inv₀ pos, Real.rpow_sub_one pos.ne']
    split_ifs <;> ring
  obtain ⟨H, analytic, real, bound⟩ := exists_analytic_mellin hy (by fun_prop) pos h_int
  refine ⟨fun s => (s - 1) * H s + κ / s, ?_, fun σ hσ => ?_, fun s hs => ?_⟩
  · exact ((differentiableOn_id.sub_const 1).mul analytic).add
      ((differentiableOn_const _).div differentiableOn_id fun _ => Complex.ne_zero_of_re_pos)
  · have : (σ - 1) * ∫ x, h x * y x ^ (σ - 1) ∂μ + κ / σ = (σ - 1) * F σ := by
      have := sub_pos.2 hσ
      rw [eq_sub_of_add_eq (split hσ)]
      field_simp
      ring
    simp only [real]
    exact_mod_cast this
  · obtain ⟨half, four⟩ := re_mem_of_mem_disc hs
    have re : 0 < s.re := by linarith
    have residue : κ / s.re ≤ 24 * F 4 := by
      have : 0 ≤ ∫ x, h x * y x ^ ((4 : ℝ) - 1) ∂μ := (norm_nonneg _).trans (bound (4 : ℝ))
      grw [eq_sub_of_add_eq (split (σ := 4) (by norm_num)), ← this, div_le_div_of_nonneg_left hκ.le one_half_pos half]
      exact le_of_eq (by ring)
    have remainder : ‖H s‖ ≤ B * (24 * F 4) + F 4 := by
      have first := (low_int re).const_mul B
      have second := converges 4 (by norm_num)
      have := norm_integral_le_of_norm_le (first.add second) (dominated four)
      rw [integral_add' first second, integral_const_mul, low_eq re] at this
      exact ((bound s).trans ((le_abs_self _).trans this)).trans (by gcongr)
    have factor : ‖s - 1‖ ≤ 3 := by
      have := norm_sub_le_norm_sub_add_norm_sub s 2 1
      norm_num at this
      linarith [mem_ball_iff_norm.1 hs]
    have pole : ‖κ / s‖ ≤ κ / s.re := by
      rw [norm_div, Complex.norm_of_nonneg hκ.le]
      exact div_le_div_of_nonneg_left hκ.le re (Complex.re_le_norm s)
    exact (norm_add_le_of_le (norm_mul_le_of_le factor remainder) (pole.trans residue)).trans_eq
      (show _ = _ * F 4 by ring)

end PolynomialFactoring
