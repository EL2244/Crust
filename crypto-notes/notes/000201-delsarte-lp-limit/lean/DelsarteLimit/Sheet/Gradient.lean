import DelsarteLimit.Curve.Average
import DelsarteLimit.Sheet.Radical

/-! # The gradient of the sheet

The paper defines `J` and `S` by two integrals and then proves a relation between them (Section 8.1). We use one
integral, the average `φ'` of `1 / (M + 2 q d)`, and put `J = q φ'` and `S = q + (1 - q²) φ'`. Its integrand is at most
a constant times `1 / d` on the whole quarter disc, so `φ'` is continuous up to the boundary by dominated
convergence. -/

noncomputable section

open Set Filter Topology MeasureTheory

namespace DelsarteLimit.Construction

/-- The function `φ'(q) = J / q`. -/
def φ' (k : ℝ) (q : ℂ) : ℂ := ∫ d : ℝ, 1 / (radical k q + 2 * q * d) ∂law k

/-- The derivative of `φ'`. -/
def φ'' (k : ℝ) (q : ℂ) : ℂ :=
  ∫ d : ℝ, -((4 * q - 2 * k ^ 2 * q * (1 - q ^ 2)) / radical k q + 2 * d) / (radical k q + 2 * q * d) ^ 2 ∂law k

variable {k c d : ℝ} {q : ℂ}

/-! ## Continuity on the quarter disc -/

/-- `M` and `q` lie in the same quadrant, so they cannot cancel. -/
theorem mul_norm_le_denominator (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (hd : d ∈ Ioc 0 1) :
    d * ‖radical k q + 2 * q‖ ≤ ‖radical k q + 2 * q * d‖ := by
  have part {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) : (d * (M + 2 * x)) ^ 2 ≤ (M + 2 * x * d) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hd.1.le (by positivity)) (by linarith [mul_le_of_le_one_left hM hd.2]) 2
  nth_rw 1 [← Complex.norm_of_nonneg hd.1.le]
  rw [← norm_mul, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  apply Real.sqrt_le_sqrt
  simpa using add_le_add (part (radical_re_nonneg k q) hq.1) (part (radical_im_nonneg hk hq) hq.2.1)

private theorem norm_radical_add_pos (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) : 0 < ‖radical k q + 2 * q‖ :=
  norm_pos_iff.2 (Complex.slitPlane_ne_zero (radical_add_mem_slitPlane hk hq))

theorem denominator_ne_zero (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (hd : d ∈ Ioc 0 1) : radical k q + 2 * q * d ≠ 0 :=
  norm_pos_iff.1 ((mul_pos hd.1 (norm_radical_add_pos hk hq)).trans_le (mul_norm_le_denominator hk hq hd))

private theorem integrand_le (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) (hc : 0 < c) (le : c ≤ ‖radical k q + 2 * q‖)
    (hd : d ∈ Ioc 0 1) : ‖1 / (radical k q + 2 * q * d)‖ ≤ (d * c)⁻¹ := by
  rw [one_div, norm_inv]
  exact inv_anti₀ (mul_pos hd.1 hc) ((mul_le_mul_of_nonneg_left le hd.1.le).trans (mul_norm_le_denominator hk hq hd))

private theorem integrable_bound (hk : k ∈ Ioc 0 1) (c : ℝ) : Integrable (fun d => (d * c)⁻¹) (law k) := by
  simpa only [add_zero, mul_inv] using (integrable_inv_add hk le_rfl).mul_const c⁻¹

theorem integrable_integrand (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) :
    Integrable (fun d : ℝ => 1 / (radical k q + 2 * q * d)) (law k) :=
  (integrable_bound hk _).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_law hk).mono fun _ => integrand_le hk hq (norm_radical_add_pos hk hq) le_rfl)

theorem re_φ' (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) :
    (φ' k q).re = ∫ d : ℝ, (1 / (radical k q + 2 * q * d)).re ∂law k :=
  (integral_re (integrable_integrand hk hq)).symm

theorem im_φ' (hk : k ∈ Ioc 0 1) (hq : q ∈ quarter) :
    (φ' k q).im = ∫ d : ℝ, (1 / (radical k q + 2 * q * d)).im ∂law k :=
  (integral_im (integrable_integrand hk hq)).symm

theorem continuousOn_φ' (hk : k ∈ Ioc 0 1) : ContinuousOn (φ' k) quarter := by
  intro q hq
  have pos := norm_radical_add_pos hk hq
  have M := continuousOn_radical hk q hq
  have large : ContinuousWithinAt (fun w => ‖radical k w + 2 * w‖) quarter q := (M.add (by fun_prop)).norm
  refine continuousWithinAt_of_dominated (eventually_nhdsWithin_of_forall fun _ hw => (integrable_integrand hk hw).1) ?_
    (integrable_bound hk (‖radical k q + 2 * q‖ / 2)) ((ae_law hk).mono fun d hd =>
      continuousWithinAt_const.div (M.fun_add (by fun_prop)) (denominator_ne_zero hk hq hd))
  filter_upwards [self_mem_nhdsWithin, large.eventually_const_le (half_lt_self pos)] with w hw le
  exact (ae_law hk).mono fun _ => integrand_le hk hw (half_pos pos) le

/-! ## The derivative -/

/-- The denominator lies on the segment from `M` to `M + 2 q`, which is in the right half-plane. -/
private theorem denominator_ne_zero_of_mem_domain (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) (hd : d ∈ Icc 0 1) :
    radical k q + 2 * q * d ≠ 0 := by
  rw [mul_comm, ← Complex.real_smul]
  exact Complex.ne_zero_of_re_pos
    ((convex_halfSpace_re_gt 0).add_smul_mem (radical_re_pos hk hq) (radical_add_re_pos hk hq) hd)

/-- We may differentiate under the average. -/
theorem hasDerivAt_φ' (hk : k ∈ Ioc 0 1) (hq : q ∈ domain k) : HasDerivAt (φ' k) (φ'' k q) q := by
  have := isFiniteMeasure_law hk
  have isOpen : IsOpen (domain k) := ((isOpen_lt continuous_const Complex.continuous_re).and
    (isOpen_lt Complex.continuous_im.abs continuous_const)).union Metric.isOpen_ball
  refine hasDerivAt_integral_of_continuous (F := fun w (d : ℝ) => 1 / (radical k w + 2 * w * d))
    (F' := fun w d => -((4 * w - 2 * k ^ 2 * w * (1 - w ^ 2)) / radical k w + 2 * d) / (radical k w + 2 * w * d) ^ 2)
    isCompact_Icc (isOpen.mem_nhds hq) (fun w hw => integrable_law hk
      (continuousOn_const.div₀ (by fun_prop) fun _ => denominator_ne_zero_of_mem_domain hk hw))
    ((ae_law hk).mono fun d hd => ⟨Ioc_subset_Icc_self hd, fun w hw => ?_⟩) fun w hw d hd => ?_
  · have := hasDerivAt_radical hk hw
    have := denominator_ne_zero_of_mem_domain hk hw (Ioc_subset_Icc_self hd)
    differentiate
    ring
  · have M : ContinuousAt (fun p : ℂ × ℝ => radical k p.1) (w, d) := (hasDerivAt_radical hk hw).continuousAt.fst'
    exact .div₀ (.neg (.add (.div₀ (by fun_prop) M (Complex.ne_zero_of_re_pos (radical_re_pos hk hw))) (by fun_prop)))
      ((M.add (by fun_prop)).pow 2) (pow_ne_zero 2 (denominator_ne_zero_of_mem_domain hk hw hd))

theorem differentiableOn_φ' (hk : k ∈ Ioc 0 1) : DifferentiableOn ℂ (φ' k) (domain k) := fun _ hq =>
  (hasDerivAt_φ' hk hq).differentiableAt.differentiableWithinAt

end DelsarteLimit.Construction
