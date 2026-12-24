import TestableCodes.Definitions
import TestableCodes.Stablest.Gaussian

/-!
# The Gaussian copula and its second derivatives

Let `J (x, y)` be the probability that two standard Gaussians with correlation `ρ` are below their `x`-quantile and
their `y`-quantile, so that `Γ_ρ (p) = J (p, p)`. For `ρ ≥ 0` this function lies above the product `x y`. Its decisive
property is that the Hessian becomes negative semidefinite when the mixed derivative is multiplied by `ρ`.
-/

noncomputable section

namespace TestableCodes.Stablest
open MeasureTheory Set

variable {ρ x y : ℝ}

/-! ## The copula as a probability -/

/-- The **Gaussian copula** `J (x, y)`. -/
def copula (ρ x y : ℝ) : ℝ :=
  (stdNormal.prod stdNormal).real {g | normalCDF g.1 ≤ x ∧ normalCDF (ρ * g.1 + √(1 - ρ ^ 2) * g.2) ≤ y}

theorem gaussianStability_eq (ρ p : ℝ) : gaussianStability ρ p = copula ρ p p := rfl

/-- A reflection exchanges the two correlated Gaussians. -/
theorem copula_comm (hρ : |ρ| ≤ 1) (x y : ℝ) : copula ρ x y = copula ρ y x := by
  have unit : ρ ^ 2 + √(1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one ρ).2 hρ)), add_sub_cancel]
  have back (s t : ℝ) : ρ * (ρ * s + √(1 - ρ ^ 2) * t) + √(1 - ρ ^ 2) * (√(1 - ρ ^ 2) * s - ρ * t) = s := by
    linear_combination s * unit
  rw [copula, ← stdNormal_prod_map_reflect unit, map_measureReal_apply (by fun_prop) (by measurable_set)]
  simp only [copula, preimage, mem_ofPred_eq, back, and_comm]

/-- `Φ` of the first Gaussian is uniform on `[0, 1]`. -/
theorem marginal (p : ℝ) : (stdNormal.prod stdNormal).real {g | normalCDF g.1 ≤ p} = max 0 (min 1 p) := by
  have first := map_measureReal_apply (μ := stdNormal.prod stdNormal) measurable_fst (s := {t | normalCDF t ≤ p})
    (by measurable_set)
  rwa [measurePreserving_fst.map_eq, stdNormal_normalCDF_le, eq_comm] at first

/-- So it lies in an interval with probability at most the length of the interval. -/
theorem strip_le (x x' : ℝ) :
    (stdNormal.prod stdNormal).real {g | x' < normalCDF g.1 ∧ normalCDF g.1 ≤ x} ≤ |x - x'| := by
  have split : {g : ℝ × ℝ | normalCDF g.1 ≤ max x x'} =
      {g | normalCDF g.1 ≤ x'} ∪ {g | x' < normalCDF g.1 ∧ normalCDF g.1 ≤ x} := by
    ext g
    simp only [mem_union, mem_ofPred_eq]
    grind
  have total := marginal (max x x')
  rw [split, measureReal_union (disjoint_left.2 fun _ below above => above.1.not_ge below) (by measurable_set),
    marginal] at total
  have := le_abs_self (x - x')
  have := abs_nonneg (x - x')
  grind

/-- The copula is `1`-Lipschitz in each variable. -/
theorem copula_le_add (ρ x x' y : ℝ) : copula ρ x y ≤ copula ρ x' y + |x - x'| := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add le_rfl (strip_le x x')))
  rintro g ⟨first, second⟩
  obtain below | above := le_or_gt (normalCDF g.1) x'
  exacts [.inl ⟨below, second⟩, .inr ⟨above, first⟩]

theorem continuous_copula (ρ y : ℝ) : Continuous (copula ρ · y) :=
  (LipschitzWith.of_le_add fun x x' => copula_le_add ρ x x' y).continuous

theorem copula_one_left (hρ : |ρ| ≤ 1) (hy : y ∈ Icc 0 1) : copula ρ 1 y = y := by
  rw [copula_comm hρ]
  simp only [copula, normalCDF_le_one, and_true, marginal, min_eq_right hy.2, max_eq_right hy.1]

theorem one_sub_sq_pos (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one ρ).2 hρ)

/-- Given that the first Gaussian is `t`, the second has mean `ρ t` and variance `1 - ρ²`. -/
theorem copula_eq_integral (hρ : |ρ| < 1) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    copula ρ x y = ∫ t in Iic (quantile x), normalCDF ((quantile y - ρ * t) / √(1 - ρ ^ 2)) ∂stdNormal := by
  rw [copula, measureReal_prod (by measurable_set), ← integral_indicator measurableSet_Iic]
  refine integral_congr fun t => ?_
  have second (s : ℝ) : ρ * t + √(1 - ρ ^ 2) * s ≤ quantile y ↔ s ≤ (quantile y - ρ * t) / √(1 - ρ ^ 2) := by
    rw [le_div_iff₀' (Real.sqrt_pos.2 (one_sub_sq_pos hρ)), le_sub_iff_add_le']
  simp only [mem_ofPred_eq, normalCDF_le_iff hx, normalCDF_le_iff hy, second, indicator_apply, mem_Iic]
  split_ifs with below
  · simp only [below, true_and, normalCDF, Iic_def]
  · simp [below]

/-! ## Its derivatives -/

/-- The joint density of two standard Gaussians with correlation `ρ`. -/
def jointPDF (ρ s t : ℝ) : ℝ := normalPDF s * normalPDF ((t - ρ * s) / √(1 - ρ ^ 2)) / √(1 - ρ ^ 2)

theorem jointPDF_nonneg (ρ s t : ℝ) : 0 ≤ jointPDF ρ s t :=
  div_nonneg (mul_pos (normalPDF_pos _) (normalPDF_pos _)).le (Real.sqrt_nonneg _)

theorem jointPDF_comm (hρ : |ρ| < 1) (s t : ℝ) : jointPDF ρ s t = jointPDF ρ t s := by
  have pos := one_sub_sq_pos hρ
  simp only [jointPDF, normalPDF_def, div_mul_div_comm, ← Real.exp_add, div_pow, Real.sq_sqrt pos.le]
  congr 3
  field_simp
  ring

/-- The derivative `∂J / ∂x`. -/
def copula₁ (ρ x y : ℝ) : ℝ := normalCDF ((quantile y - ρ * quantile x) / √(1 - ρ ^ 2))

/-- The derivative `∂²J / ∂x²`. -/
def copula₁₁ (ρ x y : ℝ) : ℝ := -ρ * jointPDF ρ (quantile x) (quantile y) / normalPDF (quantile x) ^ 2

/-- The derivative `∂²J / ∂x ∂y`. -/
def copula₁₂ (ρ x y : ℝ) : ℝ :=
  jointPDF ρ (quantile x) (quantile y) / (normalPDF (quantile x) * normalPDF (quantile y))

theorem hasDerivAt_copula (hρ : |ρ| < 1) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    HasDerivAt (copula ρ · y) (copula₁ ρ x y) x := by
  have outer := hasDerivAt_integral_below (h := fun t => normalCDF ((quantile y - ρ * t) / √(1 - ρ ^ 2)))
    (by fun_prop) (fun _ => (abs_of_nonneg (normalCDF_nonneg _)).trans_le (normalCDF_le_one _)) (quantile x)
  have chain := outer.comp x (hasDerivAt_quantile hx)
  rw [mul_right_comm, mul_inv_cancel₀ (normalPDF_pos _).ne', one_mul] at chain
  refine chain.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx' using copula_eq_integral hρ hx' hy

theorem hasDerivAt_copula₁_left (hx : x ∈ Ioo 0 1) : HasDerivAt (copula₁ ρ · y) (copula₁₁ ρ x y) x := by
  have inner := (((hasDerivAt_quantile hx).const_mul ρ).const_sub (quantile y)).div_const √(1 - ρ ^ 2)
  refine ((hasDerivAt_normalCDF _).comp x inner).congr_deriv ?_
  have := normalPDF_pos (quantile x)
  rw [copula₁₁, jointPDF]
  field_simp

theorem hasDerivAt_copula₁_right (hy : y ∈ Ioo 0 1) : HasDerivAt (copula₁ ρ x) (copula₁₂ ρ x y) y := by
  have inner := ((hasDerivAt_quantile hy).sub_const (ρ * quantile x)).div_const √(1 - ρ ^ 2)
  refine ((hasDerivAt_normalCDF _).comp y inner).congr_deriv ?_
  have := normalPDF_pos (quantile x)
  rw [copula₁₂, jointPDF]
  field_simp

private theorem continuousOn_comp_quantile (H : ℝ × ℝ → ℝ) (cont : Continuous H) :
    ContinuousOn (fun p : ℝ × ℝ => H (quantile p.1, quantile p.2)) (Ioo 0 1 ×ˢ Ioo 0 1) :=
  cont.comp_continuousOn <| continuousOn_of_forall_continuousAt fun _ hp =>
    ((hasDerivAt_quantile hp.1).continuousAt.comp continuous_fst.continuousAt).prodMk
      ((hasDerivAt_quantile hp.2).continuousAt.comp continuous_snd.continuousAt)

theorem continuousOn_copula₁₁ (ρ : ℝ) : ContinuousOn (copula₁₁ ρ).uncurry (Ioo 0 1 ×ˢ Ioo 0 1) :=
  continuousOn_comp_quantile (fun g => -ρ * jointPDF ρ g.1 g.2 / normalPDF g.1 ^ 2) <|
    .div (by unfold jointPDF; fun_prop) (by fun_prop) fun _ => (pow_pos (normalPDF_pos _) 2).ne'

theorem continuousOn_copula₁₂ (ρ : ℝ) : ContinuousOn (copula₁₂ ρ).uncurry (Ioo 0 1 ×ˢ Ioo 0 1) :=
  continuousOn_comp_quantile (fun g => jointPDF ρ g.1 g.2 / (normalPDF g.1 * normalPDF g.2)) <|
    .div (by unfold jointPDF; fun_prop) (by fun_prop) fun _ => (mul_pos (normalPDF_pos _) (normalPDF_pos _)).ne'

/-! ## Concavity -/

/-- **The Hessian, with its mixed term multiplied by `ρ`, is minus a square.** -/
theorem hessian_nonpos (hρ₀ : 0 ≤ ρ) (hρ : |ρ| < 1) (x y a b : ℝ) :
    copula₁₁ ρ x y * a ^ 2 + 2 * ρ * copula₁₂ ρ x y * a * b + copula₁₁ ρ y x * b ^ 2 ≤ 0 := by
  have square := mul_nonneg (mul_nonneg hρ₀ (jointPDF_nonneg ρ (quantile x) (quantile y)))
    (sq_nonneg (a / normalPDF (quantile x) - b / normalPDF (quantile y)))
  rw [copula₁₁, copula₁₁, copula₁₂, jointPDF_comm hρ (quantile y)]
  exact le_of_eq_of_le (by ring) (neg_nonpos.2 square)

theorem concaveOn_copula (hρ₀ : 0 ≤ ρ) (hρ : |ρ| < 1) (hy : y ∈ Ioo 0 1) : ConcaveOn ℝ (Icc 0 1) (copula ρ · y) := by
  refine concaveOn_of_hasDerivAt2_nonpos' (f' := (copula₁ ρ · y)) (f'' := (copula₁₁ ρ · y))
    (continuous_copula ρ y).continuousOn (fun x hx => ?_) (fun x hx => ?_) fun x _ => ?_
  · exact hasDerivAt_copula hρ (by simpa using hx) hy
  · exact hasDerivAt_copula₁_left (by simpa using hx)
  · simpa using hessian_nonpos hρ₀ hρ x y 1 0

/-- **The copula lies above the product.** It is concave in `x`, nonnegative at `x = 0`, and equal to `y` at `x = 1`. -/
theorem mul_le_copula (hρ₀ : 0 ≤ ρ) (hρ : |ρ| < 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Ioo 0 1) : x * y ≤ copula ρ x y :=
  calc x * y = x * copula ρ 1 y := by rw [copula_one_left hρ.le (Ioo_subset_Icc_self hy)]
    _ ≤ x * copula ρ 1 y + (1 - x) * copula ρ 0 y :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hx.2) measureReal_nonneg)
    _ ≤ copula ρ (x * 1 + (1 - x) * 0) y :=
      (concaveOn_copula hρ₀ hρ hy).2 (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) hx.1
        (sub_nonneg.2 hx.2) (add_sub_cancel x 1)
    _ = copula ρ x y := by rw [mul_one, mul_zero, add_zero]

end TestableCodes.Stablest
