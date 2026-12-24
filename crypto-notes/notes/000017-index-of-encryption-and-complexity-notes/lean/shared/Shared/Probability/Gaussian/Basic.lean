import Shared.LinearAlgebra.MeanValue
import Shared.Probability.Gaussian.Density
import Shared.Probability.Measure.Growth

/-!
# One standard Gaussian

The moment generating function, integration by parts, moments, the Fourier transform, the distribution function and
tail bounds.
-/

noncomputable section

open Set Filter Topology MeasureTheory Real

variable {f f' : ℝ → ℝ} {a b s t : ℝ}

/-! ## Exponential moments -/

theorem integrable_exp_mul_stdNormal (t : ℝ) : Integrable (fun x => exp (t * x)) stdNormal :=
  ProbabilityTheory.integrable_exp_mul_gaussianReal t

/-- The moment generating function. -/
theorem integral_exp_mul_stdNormal (t : ℝ) : ∫ x, exp (t * x) ∂stdNormal = exp (t ^ 2 / 2) :=
  (congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t).trans (by simp)

instance hasExpMoments_stdNormal : HasExpMoments stdNormal := by
  refine ⟨measurable_norm, fun C _ => ((integrable_exp_mul_stdNormal C).fun_add (integrable_exp_mul_stdNormal (-C))).of_abs_le
    (by fun_prop) fun x => ?_⟩
  rcases abs_choice x with h | h <;> simp [h, (exp_pos _).le]

private theorem normalPDF_mul_exp_sq (hs : s < 1 / 2) (x : ℝ) : normalPDF x * exp (s * x ^ 2) = normalPDF (√(1 - 2 * s) * x + 0) := by
  rw [normalPDF_def, normalPDF_def, div_mul_eq_mul_div, ← exp_add, add_zero, mul_pow, sq_sqrt (by linarith)]
  congr 2
  ring

theorem integrable_exp_mul_sq_stdNormal (hs : s < 1 / 2) : Integrable (fun x => exp (s * x ^ 2)) stdNormal := by
  rw [integrable_stdNormal_iff (by fun_prop)]
  simp only [normalPDF_mul_exp_sq hs]
  exact integrable_normalPDF.comp_affine measurable_normalPDF (sqrt_pos.2 (by linarith)).ne' _

/-- The moment generating function of the square. -/
theorem integral_exp_mul_sq_stdNormal (hs : s < 1 / 2) : ∫ x, exp (s * x ^ 2) ∂stdNormal = (√(1 - 2 * s))⁻¹ := by
  have pos : 0 < √(1 - 2 * s) := sqrt_pos.2 (by linarith)
  rw [integral_stdNormal (by fun_prop)]
  simp only [normalPDF_mul_exp_sq hs, integral_comp_affine measurable_normalPDF pos.ne', integral_normalPDF, mul_one, abs_of_pos pos]

/-! ## Integration by parts and moments -/

theorem ExpGrowth.tendsto_normalPDF_mul (hf : ExpGrowth f) : Tendsto (fun x => normalPDF x * f x) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := hf
  have limit := (tendsto_normalPDF_atTop.comp (tendsto_atTop_add_const_right _ (-C) tendsto_id)).mul_const (exp (C + C ^ 2 / 2))
  rw [zero_mul] at limit
  refine squeeze_zero_norm' ?_ limit
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp, id, ← sub_eq_add_neg, normalPDF_sub, mul_assoc, ← exp_add]
  rw [norm_eq_abs, abs_mul, abs_of_pos (normalPDF_pos x)]
  exact mul_le_mul_of_nonneg_left ((hC x).trans_eq (congrArg exp (by rw [norm_of_nonneg hx]; ring))) (normalPDF_pos x).le

/-- Gaussian integration by parts, or Stein's identity. -/
theorem integral_mul_stdNormal (deriv : ∀ x, HasDerivAt f (f' x) x) (cont : Continuous f') (hf : ExpGrowth f) (hf' : ExpGrowth f') :
    ∫ x, x * f x ∂stdNormal = ∫ x, f' x ∂stdNormal := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (deriv x).continuousAt
  have mf := cf.measurable
  have mf' := cont.measurable
  have i₁ : Integrable f' stdNormal := integrable_of_expGrowth mf' hf'
  have i₂ : Integrable (fun x => x * f x) stdNormal := by integrable_by_growth
  rw [eq_comm, ← sub_eq_zero, ← integral_sub i₁ i₂, integral_stdNormal (by fun_prop)]
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => ((hasDerivAt_normalPDF x).fun_mul (deriv x)).congr_deriv (by ring))
    ((integrable_stdNormal_iff (by fun_prop)).1 (i₁.sub' i₂)) ((integrable_stdNormal_iff mf).1 (integrable_of_expGrowth mf hf))

theorem integral_id_stdNormal : ∫ x, x ∂stdNormal = 0 := ProbabilityTheory.integral_id_gaussianReal

theorem integral_pow_add_two_stdNormal (n : ℕ) : ∫ x, x ^ (n + 2) ∂stdNormal = (n + 1) * ∫ x, x ^ n ∂stdNormal := by
  simpa [← pow_succ', integral_const_mul] using
    integral_mul_stdNormal (hasDerivAt_pow (n + 1)) (by fun_prop) (by fun_prop) (by fun_prop)

@[simp] theorem integral_sq_stdNormal : ∫ x, x ^ 2 ∂stdNormal = 1 := by simpa using integral_pow_add_two_stdNormal 0

theorem integral_pow_four_stdNormal : ∫ x, x ^ 4 ∂stdNormal = 3 := (integral_pow_add_two_stdNormal 2).trans (by norm_num)

theorem integral_pow_odd_stdNormal (k : ℕ) : ∫ x, x ^ (2 * k + 1) ∂stdNormal = 0 := by
  induction k with
  | zero => simp
  | succ k ih => exact (integral_pow_add_two_stdNormal (2 * k + 1)).trans (by rw [ih, mul_zero])

theorem integral_pow_even_stdNormal (k : ℕ) : ∫ x, x ^ (2 * k) ∂stdNormal = ∏ i ∈ Finset.range k, (2 * i + 1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => exact (integral_pow_add_two_stdNormal (2 * k)).trans (by rw [ih, Finset.prod_range_succ]; push_cast; ring)

/-- The Fourier transform. -/
theorem integral_cos_stdNormal (t c : ℝ) : ∫ x, cos (t * x + c) ∂stdNormal = exp (-t ^ 2 / 2) * cos c := by
  have int : Integrable (fun x : ℝ => Complex.exp (t * x * .I) * Complex.exp (c * .I)) stdNormal :=
    .of_bound (by fun_prop) 1 (.of_forall fun x => by simp [Complex.norm_exp])
  have h := integral_re int
  rw [integral_mul_const, ← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal] at h
  simp only [← Complex.exp_add, RCLike.re_to_complex, Complex.exp_re] at h
  simpa [sq, neg_div] using h

/-! ## The distribution function -/

instance : NullSingletonClass stdNormal := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero

theorem stdNormal_singleton (a : ℝ) : stdNormal {a} = 0 := measure_singleton a

theorem stdNormal_ae_ne (a : ℝ) : ∀ᵐ x ∂stdNormal, x ≠ a := Measure.ae_ne _ a

theorem normalCDF_eq_cdf : normalCDF = ProbabilityTheory.cdf stdNormal :=
  funext fun x => (ProbabilityTheory.cdf_eq_real _ x).symm

theorem normalCDF_nonneg (x : ℝ) : 0 ≤ normalCDF x := measureReal_nonneg
theorem normalCDF_le_one (x : ℝ) : normalCDF x ≤ 1 := measureReal_le_one
theorem normalCDF_mono : Monotone normalCDF := fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

theorem stdNormal_real_Iio (t : ℝ) : stdNormal.real (Iio t) = normalCDF t := measureReal_congr Iio_ae_eq_Iic
theorem stdNormal_real_Ioi (t : ℝ) : stdNormal.real (Ioi t) = 1 - normalCDF t := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, normalCDF]
theorem stdNormal_real_Ici (t : ℝ) : stdNormal.real (Ici t) = 1 - normalCDF t := by
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, stdNormal_real_Iio]
theorem stdNormal_real_Ioc (h : a ≤ b) : stdNormal.real (Ioc a b) = normalCDF b - normalCDF a := by
  rw [eq_sub_iff_add_eq', normalCDF,
    ← measureReal_union (s₁ := Iic a) (s₂ := Ioc a b) (disjoint_left.2 fun _ h k => not_lt.2 h k.1) measurableSet_Ioc,
    Iic_union_Ioc_eq_Iic h, normalCDF]
theorem stdNormal_real_Icc (h : a ≤ b) : stdNormal.real (Icc a b) = normalCDF b - normalCDF a :=
  (measureReal_congr Ioc_ae_eq_Icc.symm).trans (stdNormal_real_Ioc h)
theorem stdNormal_real_Ico (h : a ≤ b) : stdNormal.real (Ico a b) = normalCDF b - normalCDF a :=
  (measureReal_congr Ico_ae_eq_Icc).trans (stdNormal_real_Icc h)

theorem normalCDF_neg (t : ℝ) : normalCDF (-t) = 1 - normalCDF t := by
  rw [normalCDF, ← stdNormal_map_neg, map_measureReal_apply (by fun_prop) measurableSet_Iic, ← stdNormal_real_Ici]
  exact congrArg _ (Set.ext fun _ => by simp)

@[simp] theorem normalCDF_zero : normalCDF 0 = 1 / 2 := by
  have h := normalCDF_neg 0
  rw [neg_zero] at h
  linarith

theorem normalCDF_sub (a b : ℝ) : normalCDF b - normalCDF a = ∫ x in a..b, normalPDF x := by
  have ordered {a b : ℝ} (h : a ≤ b) : normalCDF b - normalCDF a = ∫ x in a..b, normalPDF x := by
    rw [← stdNormal_real_Ioc h, stdNormal_real_apply measurableSet_Ioc, intervalIntegral.integral_of_le h,
      integral_indicator measurableSet_Ioc]
  rcases le_total a b with h | h
  · exact ordered h
  · rw [intervalIntegral.integral_symm, ← ordered h, neg_sub]

theorem hasDerivAt_normalCDF (x : ℝ) : HasDerivAt normalCDF (normalPDF x) x := by
  simpa only [← normalCDF_sub, sub_add_cancel] using (continuous_normalPDF.hasDerivAt_integral 0 x).add_const (normalCDF 0)

@[fun_prop] theorem continuous_normalCDF : Continuous normalCDF :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_normalCDF x).continuousAt
@[fun_prop] theorem measurable_normalCDF : Measurable normalCDF := continuous_normalCDF.measurable
@[fun_prop] theorem expGrowth_normalCDF {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} : ExpGrowth fun x => normalCDF (f x) :=
  .of_bounded fun x => (abs_of_nonneg (normalCDF_nonneg (f x))).trans_le (normalCDF_le_one _)
@[fun_prop] theorem expGrowth_normalPDF {E : Type*} [SeminormedAddCommGroup E] {f : E → ℝ} : ExpGrowth fun x => normalPDF (f x) :=
  .of_bounded fun x => (abs_of_pos (normalPDF_pos (f x))).trans_le (normalPDF_le _)

theorem normalCDF_strictMono : StrictMono normalCDF := fun _ _ h =>
  lt_of_hasDerivAt_pos h (fun x _ => hasDerivAt_normalCDF x) fun x _ => normalPDF_pos x
theorem normalCDF_pos (x : ℝ) : 0 < normalCDF x := (normalCDF_nonneg _).trans_lt (normalCDF_strictMono (sub_one_lt x))
theorem normalCDF_lt_one (x : ℝ) : normalCDF x < 1 := (normalCDF_strictMono (lt_add_one x)).trans_le (normalCDF_le_one _)

/-- Anticoncentration: an interval has probability at most its length over `√(2π)`. -/
theorem abs_normalCDF_sub_le (a b : ℝ) : |normalCDF b - normalCDF a| ≤ |b - a| / √(2 * π) :=
  (abs_sub_le_mul_of_hasDerivAt (s := univ) (fun x _ => hasDerivAt_normalCDF x)
    (fun x _ => (abs_of_pos (normalPDF_pos x)).trans_le (normalPDF_le x)) trivial trivial).trans_eq (by ring)

/-! ## Tails -/

/-- The Gaussian tail bound. -/
theorem one_sub_normalCDF_le (ht : 0 ≤ t) : 1 - normalCDF t ≤ exp (-t ^ 2 / 2) / 2 := by
  have half : exp (-t ^ 2 / 2) / 2 = stdNormal.real (Ici 0) * exp (-t ^ 2 / 2) := by
    rw [stdNormal_real_Ici, normalCDF_zero]
    ring
  rw [half, ← stdNormal_real_Ici, stdNormal_real_apply measurableSet_Ici, stdNormal_real_apply measurableSet_Ici,
    ← integral_add_right_eq_self ((Ici t).indicator normalPDF) t, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => indicator_nonneg (fun x _ => (normalPDF_pos x).le) _)
    ((integrable_normalPDF.indicator measurableSet_Ici).mul_const _) (.of_forall fun x => ?_)
  simp only [indicator_apply, mem_Ici, le_add_iff_nonneg_left]
  split_ifs with hx
  · rw [← sub_neg_eq_add, normalPDF_sub]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [mul_nonneg ht hx])) (normalPDF_pos x).le
  · rw [zero_mul]

theorem stdNormal_abs_ge_le (ht : 0 ≤ t) : stdNormal.real {x | t ≤ |x|} ≤ exp (-t ^ 2 / 2) := by
  have cover : {x | t ≤ |x|} ⊆ Iic (-t) ∪ Ici t := fun x (hx : t ≤ |x|) => show x ≤ -t ∨ t ≤ x from le_abs'.1 hx
  refine ((measureReal_mono cover).trans (measureReal_union_le _ _)).trans ?_
  rw [stdNormal_real_Ici, ← normalCDF, normalCDF_neg]
  linarith [one_sub_normalCDF_le ht]

theorem tendsto_normalCDF_atTop : Tendsto normalCDF atTop (𝓝 1) := normalCDF_eq_cdf ▸ ProbabilityTheory.tendsto_cdf_atTop _

theorem tendsto_normalCDF_atBot : Tendsto normalCDF atBot (𝓝 0) := normalCDF_eq_cdf ▸ ProbabilityTheory.tendsto_cdf_atBot _

theorem tendsto_one_sub_normalCDF : Tendsto (fun t => 1 - normalCDF t) atTop (𝓝 0) := by
  simpa using tendsto_normalCDF_atTop.const_sub 1

theorem integral_Ioi_id_stdNormal (t : ℝ) : ∫ x, (Ioi t).indicator (fun x => x) x ∂stdNormal = normalPDF t := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (f' := fun x => normalPDF x * x)
    (fun x _ => (hasDerivAt_normalPDF x).fun_neg.congr_deriv (by ring))
    ((integrable_stdNormal_iff measurable_id').1 (by integrable_by_growth)).integrableOn tendsto_normalPDF_atTop.neg
  rw [neg_zero, zero_sub, neg_neg, ← integral_indicator measurableSet_Ioi] at h
  rw [integral_stdNormal (measurable_id'.indicator measurableSet_Ioi), ← h]
  exact integral_congr fun x => by by_cases hx : t < x <;> simp [hx]

theorem integral_abs_stdNormal : ∫ x, |x| ∂stdNormal = 2 / √(2 * π) := by
  have int : Integrable (fun x : ℝ => x) stdNormal := by integrable_by_growth
  have e (x : ℝ) : |x| = 2 * (Ioi 0).indicator (fun x => x) x - x := by
    rcases lt_or_ge 0 x with h | h
    · simp [h, abs_of_pos h, two_mul]
    · simp [h, abs_of_nonpos h]
  simp only [e, integral_sub ((int.indicator measurableSet_Ioi).const_mul 2) int, integral_const_mul, integral_Ioi_id_stdNormal]
  simp [normalPDF_def, div_eq_mul_inv]

/-- Mills' inequality. -/
theorem mul_one_sub_normalCDF_le (t : ℝ) : t * (1 - normalCDF t) ≤ normalPDF t := by
  rw [← stdNormal_real_Ioi, mul_comm, ← smul_eq_mul, ← integral_indicator_const t measurableSet_Ioi, ← integral_Ioi_id_stdNormal]
  refine integral_mono ((integrable_const t).indicator measurableSet_Ioi)
    (Integrable.indicator (by integrable_by_growth) measurableSet_Ioi) fun x => ?_
  by_cases h : t < x
  · simp [h, h.le]
  · simp [h]

/-- The matching lower bound on the tail. -/
theorem le_one_sub_normalCDF (t : ℝ) : t / (1 + t ^ 2) * normalPDF t ≤ 1 - normalCDF t := by
  have pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
  have bounded : ExpGrowth fun x : ℝ => x / (1 + x ^ 2) := .of_bounded (C := 1) fun x => by
    rw [abs_div, abs_of_pos (pos x), div_le_one (pos x)]
    linarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
  have limit := tendsto_one_sub_normalCDF.sub bounded.tendsto_normalPDF_mul
  have anti := antitone_of_hasDerivAt_nonpos (f' := fun x => -(2 * normalPDF x / (1 + x ^ 2) ^ 2))
    (fun x => (((hasDerivAt_normalCDF x).const_sub 1).fun_sub ((hasDerivAt_normalPDF x).fun_mul
      ((hasDerivAt_id' x).fun_div ((hasDerivAt_pow 2 x).const_add 1) (pos x).ne'))).congr_deriv (by
        have := pos x
        push_cast
        field_simp
        ring))
    fun x => neg_nonpos.2 (by have := normalPDF_pos x; positivity)
  have h := le_of_tendsto limit (eventually_atTop.2 ⟨t, fun _ h => anti h⟩)
  linarith
