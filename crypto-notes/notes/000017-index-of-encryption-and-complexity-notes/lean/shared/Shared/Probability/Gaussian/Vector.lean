import Shared.Probability.Gaussian.Basic

/-!
# A standard Gaussian vector

Its moment generating function and Fourier transform, the density of a shift, integration by parts, covariances, and the
concentration of its length.
-/

noncomputable section

open Set Function MeasureTheory Real
open ENNReal (ofReal)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

instance isProbabilityMeasure_stdGaussian : IsProbabilityMeasure (stdGaussian ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
instance hasExpMoments_stdGaussian : HasExpMoments (stdGaussian ι) := HasExpMoments.pi

/-! ## Coordinates -/

@[simp] theorem stdGaussian_map_eval (i : ι) : (stdGaussian ι).map (fun x => x i) = stdNormal :=
  (measurePreserving_eval _ i).map_eq

theorem stdGaussian_map_comp {e : κ → ι} (he : Injective e) : (stdGaussian ι).map (fun x k => x (e k)) = stdGaussian κ := by
  have h := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => stdNormal) fun _ => aemeasurable_id).precomp he
  exact ((ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun k => (measurable_pi_apply (e k)).aemeasurable).1 h).trans
    (congrArg Measure.pi (funext fun k => stdGaussian_map_eval (e k)))

theorem stdGaussian_map_sumElim : ((stdGaussian ι).prod (stdGaussian κ)).map (fun p => Sum.elim p.1 p.2) = stdGaussian (ι ⊕ κ) :=
  (measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ κ => stdNormal).map_eq

theorem integral_eval_stdGaussian (i : ι) {f : ℝ → ℝ} (hf : Measurable f) : ∫ x, f (x i) ∂stdGaussian ι = ∫ y, f y ∂stdNormal :=
  integral_comp_eval (X := fun _ => ℝ) (μ := fun _ : ι => stdNormal) (i := i) hf.aestronglyMeasurable

theorem integral_prod_stdGaussian (f : ι → ℝ → ℝ) :
    ∫ x, ∏ i, f i (x i) ∂stdGaussian ι = ∏ i, ∫ y, f i y ∂stdNormal := integral_fintype_prod_eq_prod f

/-! ## Transforms -/

/-- The moment generating function. -/
theorem integral_exp_dotProduct_stdGaussian (a : ι → ℝ) : ∫ x, exp (a ⬝ᵥ x) ∂stdGaussian ι = exp (a ⬝ᵥ a / 2) := by
  simp only [dotProduct, Finset.sum_div, exp_sum]
  rw [integral_prod_stdGaussian fun i y => exp (a i * y)]
  simp only [integral_exp_mul_stdNormal, sq]

/-- The Fourier transform. -/
theorem integral_cos_stdGaussian (a : ι → ℝ) (c : ℝ) : ∫ x, cos (a ⬝ᵥ x + c) ∂stdGaussian ι = exp (-(a ⬝ᵥ a) / 2) * cos c := by
  classical
  suffices h : ∀ t : Finset ι, ∫ x, cos (∑ i ∈ t, a i * x i + c) ∂stdGaussian ι = exp (-(∑ i ∈ t, a i * a i) / 2) * cos c from h _
  intro t
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    have int : Integrable (fun x => cos (∑ j ∈ insert i t, a j * x j + c)) (stdGaussian ι) := by integrable_by_growth
    have e (x : ι → ℝ) (y : ℝ) : ∑ j ∈ t, a j * update x i y j = ∑ j ∈ t, a j * x j :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [stdGaussian] at int ih ⊢
    rw [integral_pi_update i (by fun_prop) int]
    simp only [Finset.sum_insert hi, update_self, e, add_assoc, integral_cos_stdNormal, integral_const_mul, ih]
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring

/-- The density of a shifted Gaussian vector with respect to the unshifted one. -/
theorem stdGaussian_map_add (m : ι → ℝ) :
    (stdGaussian ι).map (fun z => m + z) = (stdGaussian ι).withDensity fun x => ofReal (exp (m ⬝ᵥ x - m ⬝ᵥ m / 2)) := by
  refine (Measure.pi_map_pi (μ := fun _ => stdNormal) (f := fun i z => m i + z) fun _ => by fun_prop).trans
    (Measure.pi_eq fun s hs => ?_)
  have factor (i : ι) : stdNormal.map (fun z => m i + z) (s i) = ofReal (∫ y in s i, exp (m i * y - m i ^ 2 / 2) ∂stdNormal) := by
    have int : Integrable (fun y => exp (m i * y - m i ^ 2 / 2)) stdNormal := by integrable_by_growth
    rw [stdNormal_map_add, withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal int.restrict (ae_of_all _ fun _ => (exp_pos _).le)]
  have int : Integrable (fun x => exp (m ⬝ᵥ x - m ⬝ᵥ m / 2)) (stdGaussian ι) := by integrable_by_growth
  simp only [factor]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun _ => (exp_pos _).le,
    ← integral_fintype_prod_eq_prod (μ := fun i => stdNormal.restrict (s i)) fun i y => exp (m i * y - m i ^ 2 / 2),
    ← Measure.restrict_pi_pi, withDensity_apply _ (.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal int.restrict (ae_of_all _ fun _ => (exp_pos _).le)]
  simp only [stdGaussian, ← exp_sum, Finset.sum_sub_distrib, dotProduct, Finset.sum_div, sq]

theorem integral_add_stdGaussian (m : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Measurable f) :
    ∫ z, f (m + z) ∂stdGaussian ι = ∫ x, exp (m ⬝ᵥ x - m ⬝ᵥ m / 2) * f x ∂stdGaussian ι := by
  rw [← integral_map (φ := fun z => m + z) (by fun_prop) hf.aestronglyMeasurable, stdGaussian_map_add,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

/-! ## Integration by parts and covariances -/

/-- Gaussian integration by parts, where `f'` is the partial derivative of `f` in coordinate `i`. -/
theorem integral_mul_stdGaussian [DecidableEq ι] (i : ι) {f f' : (ι → ℝ) → ℝ}
    (deriv : ∀ x, HasDerivAt (fun y => f (update x i y)) (f' x) (x i)) (mf : Measurable f) (cont : Continuous f')
    (hf : ExpGrowth f) (hf' : ExpGrowth f') : ∫ x, x i * f x ∂stdGaussian ι = ∫ x, f' x ∂stdGaussian ι := by
  rw [stdGaussian, integral_pi_update i cont.measurable (integrable_of_expGrowth cont.measurable hf'),
    integral_pi_update i (f := fun x => x i * f x) (by fun_prop) (by integrable_by_growth)]
  refine integral_congr fun x => ?_
  have line : LinearGrowth fun y : ℝ => update x i y := (LinearGrowth.const x).update i .id
  have continuous : Continuous fun y : ℝ => update x i y := continuous_const.update i continuous_id
  simp only [update_self]
  exact integral_mul_stdNormal (fun y => by simpa using deriv (update x i y)) (cont.comp continuous) (hf.comp line) (hf'.comp line)

@[simp] theorem integral_apply_stdGaussian (i : ι) : ∫ x, x i ∂stdGaussian ι = 0 :=
  (integral_eval_stdGaussian i measurable_id').trans integral_id_stdNormal

theorem integral_apply_mul_stdGaussian [DecidableEq ι] (i j : ι) : ∫ x, x i * x j ∂stdGaussian ι = if i = j then 1 else 0 := by
  refine (integral_mul_stdGaussian i (f := fun x => x j) (f' := fun _ => if i = j then 1 else 0) (fun x => ?_)
    (by fun_prop) continuous_const (by fun_prop) (.const _)).trans (by simp)
  rcases eq_or_ne i j with rfl | h
  · simpa using hasDerivAt_id' (x i)
  · simpa [h, h.symm] using hasDerivAt_const (x i) (x j)

theorem integral_dotProduct_stdGaussian (a : ι → ℝ) : ∫ x, a ⬝ᵥ x ∂stdGaussian ι = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => by integrable_by_growth]
  simp [integral_const_mul]

theorem integral_dotProduct_mul_stdGaussian (a b : ι → ℝ) : ∫ x, (a ⬝ᵥ x) * (b ⬝ᵥ x) ∂stdGaussian ι = a ⬝ᵥ b := by
  classical
  simp only [dotProduct, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => by integrable_by_growth]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (x : ι → ℝ) (j : ι) : a i * x i * (b j * x j) = a i * b j * (x i * x j) := by ring
  rw [integral_finsetSum _ fun j _ => by integrable_by_growth]
  refine (Finset.sum_congr rfl fun j _ => (integral_congr_ae (ae_of_all _ (e · j))).trans (integral_const_mul _ _)).trans ?_
  simp [integral_apply_mul_stdGaussian]

theorem integral_dotProduct_self_stdGaussian : ∫ x, x ⬝ᵥ x ∂stdGaussian ι = Fintype.card ι := by
  classical
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => by integrable_by_growth]
  simp [integral_apply_mul_stdGaussian]

/-! ## The length -/

private theorem chiSquare_tail {r : ℝ} (hr : 0 < r) :
    (stdGaussian ι).real {x | 0 ≤ (r - 1) * (x ⬝ᵥ x - r * Fintype.card ι)} ≤ exp (-(Fintype.card ι * (r - 1 - log r)) / 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = (1 - 2 * s)⁻¹ := ⟨(1 - r⁻¹) / 2, by rw [mul_div_cancel₀ _ two_ne_zero, sub_sub_cancel, inv_inv]⟩
  have pos : 0 < 1 - 2 * s := inv_pos.1 hr
  have hs : s < 1 / 2 := by linarith
  have int : Integrable (fun x : ι → ℝ => ∏ i, exp (s * x i ^ 2)) (stdGaussian ι) :=
    Integrable.fintype_prod fun _ => integrable_exp_mul_sq_stdNormal hs
  have value := integral_prod_stdGaussian fun (_ : ι) y => exp (s * y ^ 2)
  have excess : (1 - 2 * s)⁻¹ - 1 = 2 * (1 - 2 * s)⁻¹ * s := by linarith [inv_mul_cancel₀ pos.ne']
  refine (measureReal_le_integral (by measurable_set) (int.mul_const (exp (-(s * ((1 - 2 * s)⁻¹ * Fintype.card ι)))))
    (fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le) fun x hx => ?_).trans_eq ?_
  · rw [mem_ofPred_eq, excess, mul_assoc, mul_nonneg_iff_of_pos_left (by positivity), dotProduct] at hx
    simp only [← exp_sum, ← exp_add, one_le_exp_iff, ← Finset.mul_sum, sq]
    linarith
  · rw [integral_mul_const, value, integral_exp_mul_sq_stdNormal hs, Finset.prod_const, Finset.card_univ, ← sqrt_inv,
      ← exp_log (sqrt_pos.2 hr), ← exp_nat_mul, ← exp_add, log_sqrt hr.le, excess]
    exact congrArg exp (by ring)

/-- The upper tail of the squared length. -/
theorem stdGaussian_sq_ge_le {r : ℝ} (hr : 1 ≤ r) :
    (stdGaussian ι).real {x | r * Fintype.card ι ≤ x ⬝ᵥ x} ≤ exp (-(Fintype.card ι * (r - 1 - log r)) / 2) :=
  (measureReal_mono fun _ h => mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 h)).trans (chiSquare_tail (by linarith))

/-- The lower tail of the squared length. -/
theorem stdGaussian_sq_le_le {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1) :
    (stdGaussian ι).real {x | x ⬝ᵥ x ≤ r * Fintype.card ι} ≤ exp (-(Fintype.card ι * (r - 1 - log r)) / 2) :=
  (measureReal_mono fun _ h => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hr) (sub_nonpos.2 h)).trans (chiSquare_tail h0)

/-- All coordinates are small. -/
theorem stdGaussian_exists_abs_ge_le {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian ι).real {x | ∃ i, t ≤ |x i|} ≤ Fintype.card ι * exp (-t ^ 2 / 2) := by
  have each (i : ι) : (stdGaussian ι).real {x | t ≤ |x i|} ≤ exp (-t ^ 2 / 2) := by
    have h := stdNormal_abs_ge_le ht
    rwa [← stdGaussian_map_eval i, map_measureReal_apply (by fun_prop) (by measurable_set)] at h
  exact (measureReal_exists_le _).trans ((Finset.sum_le_sum fun i _ => each i).trans_eq (by simp))
