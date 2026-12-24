import TestableCodes.Stablest.Copula

/-!
# Known values of the Gaussian noise stability

These theorems test the definition of `gaussianStability`, and no other proof uses them. Sheppard's formula gives
`Γ_ρ (1 / 2)`, the limit of the noise stability of the majority functions. It is less than the noise stability of a
coordinate function, so the bound in Majority is Stablest does tell the two kinds of function apart.
-/

noncomputable section

namespace TestableCodes
open Filter MeasureTheory Real Set Stablest Topology

variable {ρ p θ : ℝ}

/-- Without correlation the two Gaussians are independent. -/
theorem gaussianStability_zero (hp : p ∈ Icc 0 1) : gaussianStability 0 p = p ^ 2 := by
  have square : gaussianStability 0 p =
      (stdNormal.prod stdNormal).real ({t | normalCDF t ≤ p} ×ˢ {t | normalCDF t ≤ p}) :=
    congrArg (stdNormal.prod stdNormal).real (Set.ext fun g => by simp)
  rw [square, measureReal_prod_prod, stdNormal_normalCDF_le, min_eq_right hp.2, max_eq_right hp.1, sq]

/-- With full correlation they are equal. -/
theorem gaussianStability_one (hp : p ∈ Icc 0 1) : gaussianStability 1 p = p := by
  simpa [gaussianStability, hp.1, hp.2] using marginal p

namespace Stablest

/-- The Gaussian measure of the wedge of the points `(t, s)` with `t ≤ 0` and `s ≤ -t c`. -/
def wedge (c : ℝ) : ℝ := ∫ t in Iic 0, normalCDF (-t * c) ∂stdNormal

theorem gaussianStability_eq_wedge (hρ : |ρ| < 1) : gaussianStability ρ (1 / 2) = wedge (ρ / √(1 - ρ ^ 2)) := by
  have half : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have median : quantile (1 / 2) = 0 := normalCDF_strictMono.injective (by rw [normalCDF_quantile half, normalCDF_zero])
  have slope (t : ℝ) : (0 - ρ * t) / √(1 - ρ ^ 2) = -t * (ρ / √(1 - ρ ^ 2)) := by ring
  simp only [gaussianStability_eq, copula_eq_integral hρ half half, median, slope, wedge]

/-- The integral along the moving edge of the wedge. Its integrand has an elementary primitive. -/
theorem integral_edge (c : ℝ) : ∫ t in Iic 0, normalPDF (-t * c) * -t ∂stdNormal = 1 / (2 * π * (1 + c ^ 2)) := by
  have primitive (t : ℝ) : HasDerivAt (fun t => normalPDF t * normalPDF (t * c) / -(1 + c ^ 2))
      (normalPDF t * (normalPDF (t * c) * t)) t := by
    have inner := (hasDerivAt_normalPDF _).comp t (hasDerivAt_mul_const c)
    refine (((hasDerivAt_normalPDF t).mul inner).div_const _).congr_deriv ?_
    rw [Function.comp_apply]
    field
  have limit : Tendsto (fun t => normalPDF t * normalPDF (t * c)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => (mul_pos (normalPDF_pos _) (normalPDF_pos _)).le)
      (fun t => mul_le_of_le_one_right (normalPDF_pos t).le (by linarith [normalPDF_le_half (t * c)]))
      tendsto_normalPDF_atTop
  have total := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun t _ => primitive t)
    (fun t pos => (mul_pos (normalPDF_pos _) (mul_pos (normalPDF_pos _) pos)).le) (limit.div_const _)
  have peak : normalPDF 0 * normalPDF 0 = 1 / (2 * π) := by
    rw [normalPDF_def, div_mul_div_comm, mul_self_sqrt two_pi_pos.le]
    simp
  rw [setIntegral_stdNormal measurableSet_Iic, ← neg_zero, ← integral_comp_neg_Ioi]
  simp only [neg_neg, normalPDF_neg, total, zero_mul, peak]
  field

theorem hasDerivAt_wedge (c : ℝ) : HasDerivAt wedge (1 / (2 * π * (1 + c ^ 2))) c := by
  rw [← integral_edge]
  refine hasDerivAt_integral (F := fun c t => normalCDF (-t * c)) (F' := fun c t => normalPDF (-t * c) * -t)
    (g := fun t => |t|) ⟨sub_one_lt c, lt_add_one c⟩ (fun _ => by fun_prop)
    (.of_bounded (C := 1) (by fun_prop) fun t => ?_) (.restrict (by integrable_by_growth)) (fun c _ t => ?_)
    fun c _ t => (hasDerivAt_normalCDF _).comp c (hasDerivAt_const_mul (-t))
  · exact (abs_of_nonneg (normalCDF_nonneg _)).trans_le (normalCDF_le_one _)
  · rw [abs_mul, abs_neg, abs_of_pos (normalPDF_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg t) ((normalPDF_le_half _).trans (by norm_num))

/-- The measure of a wedge is proportional to its angle `π - θ`. -/
theorem wedge_cot (hθ : θ ∈ Ioo 0 π) : wedge (cos θ / sin θ) = 1 / 2 - θ / (2 * π) := by
  have constant : ∀ θ ∈ Ioo 0 π, HasDerivAt (fun θ => wedge (cos θ / sin θ) + θ / (2 * π)) 0 θ := fun θ hθ => by
    have pos := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    refine (((hasDerivAt_wedge _).comp θ ((hasDerivAt_cos θ).fun_div (hasDerivAt_sin θ) pos.ne')).add
      ((hasDerivAt_id' θ).div_const _)).congr_deriv ?_
    field_simp
    ring
  have quadrant : wedge 0 = (1 / 2) ^ 2 := by
    rw [← gaussianStability_zero ⟨by norm_num, by norm_num⟩, gaussianStability_eq_wedge (by simp), zero_div]
  have same := eq_of_hasDerivAt_zero constant hθ ⟨half_pos pi_pos, half_lt_self pi_pos⟩
  have quarter : π / 2 / (2 * π) = 1 / 4 := by rw [div_eq_iff (by positivity)]; ring
  simp only [cos_pi_div_two, zero_div, quadrant, quarter] at same
  linarith

end Stablest

/-- **Sheppard's formula.** -/
theorem gaussianStability_half (hρ : |ρ| < 1) : gaussianStability ρ (1 / 2) = 1 / 2 - arccos ρ / (2 * π) := by
  obtain ⟨lower, upper⟩ := abs_lt.1 hρ
  have angle : arccos ρ ∈ Ioo 0 π := ⟨arccos_pos.2 upper, arccos_lt_pi.2 lower⟩
  rw [gaussianStability_eq_wedge hρ, ← wedge_cot angle, cos_arccos lower.le upper.le, sin_arccos]

/-- A coordinate function has mean `1 / 2` and noise stability `(1 + ρ) / 4`, which is more. -/
theorem gaussianStability_half_lt (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) : gaussianStability ρ (1 / 2) < (1 + ρ) / 4 := by
  have jordan := mul_lt_sin (arcsin_pos.2 hρ₀) (arcsin_lt_pi_div_two.2 hρ₁)
  rw [sin_arcsin (by linarith) hρ₁.le] at jordan
  calc gaussianStability ρ (1 / 2)
    _ = (1 + 2 / π * arcsin ρ) / 4 := by
      rw [gaussianStability_half (abs_lt.2 ⟨by linarith, hρ₁⟩), arccos_eq_pi_div_two_sub_arcsin]
      field
    _ < (1 + ρ) / 4 := by gcongr

end TestableCodes
