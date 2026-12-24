import ConcreteGap.Cut.Gaussian.Slope

/-!
# Half-spaces lose the most under a translation

Moving a set of Gaussian measure `Φ a` by a vector of length `r` leaves it a measure of at least `Φ (a - r)`. This is the lemma
of Neyman and Pearson. It follows that the flow on the scale `Φ` flattens every function as fast as it flattens a linear one.
-/

noncomputable section
namespace ConcreteGap.Gaussian
open MeasureTheory Real Matrix

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ} {B a r s t : ℝ} {h : ι → ℝ}

theorem measure_halfSpace (pos : 0 < h ⬝ᵥ h) (a : ℝ) :
    (stdGaussian ι).real {x | h ⬝ᵥ x ≤ √(h ⬝ᵥ h) * a} = normalCDF a := by
  refine (map_measureReal_apply (f := fun x => h ⬝ᵥ x) (by fun_prop) measurableSet_Iic).symm.trans ?_
  rw [stdGaussian_map_dotProduct, gaussianReal_toNNReal, map_measureReal_apply (by fun_prop) measurableSet_Iic, normalCDF]
  exact congrArg _ (Set.ext fun z => by
    simp only [Set.mem_preimage, Set.mem_Iic, zero_add, mul_le_mul_iff_of_pos_left (sqrt_pos.2 pos)])

open Classical in
theorem measure_translate_sub {D : (ι → ℝ) → Prop} (mD : Measurable D) (h : ι → ℝ) (c : ℝ) :
    (stdGaussian ι).real {x | D (h + x)} - c * (stdGaussian ι).real {x | D x} =
      ∫ x, (exp (h ⬝ᵥ x - h ⬝ᵥ h / 2) - c) * (if D x then 1 else 0) ∂stdGaussian ι := by
  simp only [sub_mul]
  rw [integral_sub (by integrable_by_growth) (by integrable_by_growth), integral_const_mul, integral_ite_one mD.setOf,
    ← integral_add_stdGaussian h (by fun_prop), integral_ite_one (by measurable_set)]

/-- **Translation.** A set of measure `Φ a`, moved by at most `r`, keeps a measure of at least `Φ (a - r)`. -/
theorem le_measure_translate {D : (ι → ℝ) → Prop} (mD : Measurable D) (r0 : 0 ≤ r) (short : h ⬝ᵥ h ≤ r ^ 2)
    (large : normalCDF a ≤ (stdGaussian ι).real {x | D x}) : normalCDF (a - r) ≤ (stdGaussian ι).real {x | D (h + x)} := by
  rcases (dot_self_nonneg h).eq_or_lt with zero | pos
  · simpa only [dotProduct_self_eq_zero.1 zero.symm, zero_add] using (normalCDF_mono (by linarith)).trans large
  have length : √(h ⬝ᵥ h) ≤ r := sqrt_le_iff.2 ⟨r0, short⟩
  refine (normalCDF_mono (sub_le_sub_left length a)).trans ?_
  -- The half-space is the set on which the density of the translation is below `c`.
  set c := exp (√(h ⬝ᵥ h) * a - h ⬝ᵥ h / 2) with hc
  have half := measure_translate_sub (D := fun x => h ⬝ᵥ x ≤ √(h ⬝ᵥ h) * a) (by fun_prop) h c
  have moved : {x : ι → ℝ | h ⬝ᵥ (h + x) ≤ √(h ⬝ᵥ h) * a} = {x | h ⬝ᵥ x ≤ √(h ⬝ᵥ h) * (a - √(h ⬝ᵥ h))} := by
    simp only [dotProduct_add, mul_sub, mul_self_sqrt pos.le, le_sub_iff_add_le']
  rw [moved, measure_halfSpace pos, measure_halfSpace pos] at half
  have compare := (half.le.trans (integral_mono (by integrable_by_growth) (by integrable_by_growth) fun x => by
    rcases le_or_gt (h ⬝ᵥ x) (√(h ⬝ᵥ h) * a) with below | above
    · have : exp (h ⬝ᵥ x - h ⬝ᵥ h / 2) ≤ c := exp_le_exp.2 (by linarith)
      rw [ite_eq_left below]; split_ifs <;> linarith
    · have : c ≤ exp (h ⬝ᵥ x - h ⬝ᵥ h / 2) := exp_le_exp.2 (by linarith)
      rw [ite_eq_right above.not_ge]; split_ifs <;> linarith)).trans (measure_translate_sub mD h c).ge
  linarith [mul_le_mul_of_nonneg_left large (show 0 ≤ c from (exp_pos _).le)]

theorem measure_sumElim {κ : Type*} [Fintype κ] {ψ : (ι ⊕ κ → ℝ) → Prop} (mψ : Measurable ψ) :
    (stdGaussian (ι ⊕ κ)).real {x | ψ x} = ∫ x, (stdGaussian κ).real {y | ψ (Sum.elim x y)} ∂stdGaussian ι := by
  have join : Measurable fun p : (ι → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2 :=
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm.measurable
  rw [← stdGaussian_map_sumElim, map_measureReal_apply join mψ.setOf]
  exact measureReal_prod (join mψ.setOf)

/-- The mean of `Φ ∘ F` is the measure of the set under the graph of `F`. -/
theorem integral_normalCDF_eq (mF : Measurable F) :
    ∫ z, normalCDF (F z) ∂stdGaussian ι = (stdGaussian (ι ⊕ Unit)).real {x | x (.inr ()) ≤ F fun i => x (.inl i)} := by
  rw [measure_sumElim (by fun_prop)]
  refine integral_congr fun z => ?_
  rw [normalCDF, ← stdGaussian_map_eval (), map_measureReal_apply (by fun_prop) measurableSet_Iic]
  rfl

/-- The flow takes the slope `1/√s` to `1/√(s + t)`. -/
theorem HasSlope.after_flow (slope : HasSlope (√s)⁻¹ F) (hF : Bounded B F) (hs : 0 < s) (ht : 0 ≤ t) :
    HasSlope (√(s + t))⁻¹ (flow normalCDF t F) := fun x u => by
  have mF := hF.measurable
  have total : 0 < s + t := by linarith
  have large := (apply_flow (g := normalCDF) hF t (x + u)).le
  rw [integral_normalCDF_eq (by fun_prop)] at large
  -- Part of `u` is undone by moving the noise, and the rest by moving the graph.
  have moved := le_measure_translate (h := Sum.elim ((-√t / (s + t)) • u) fun _ => √s / (s + t) * l2Norm u)
    (r := (√(s + t))⁻¹ * l2Norm u) (by fun_prop) (mul_nonneg (by positivity) (l2Norm_nonneg u)) (by
      rw [sumElim_dotProduct_sumElim, smul_dot_self, dotProduct_self_eq_l2Norm_sq u]
      simp only [dotProduct, Fintype.sum_unique, ← sq, mul_pow, div_pow, neg_sq, inv_pow, sq_sqrt ht, sq_sqrt hs.le,
        sq_sqrt total.le]
      exact le_of_eq (by field_simp; ring)) large
  rw [← sub_le_iff_le_add, ← normalCDF_strictMono.le_iff_le, apply_flow (g := normalCDF) hF, integral_normalCDF_eq (by fun_prop)]
  refine moved.trans (measureReal_mono fun z hz => ?_)
  have point : (x + u + √t • fun i => -√t / (s + t) * u i + z (.inl i)) = (x + √t • fun i => z (.inl i)) + (s / (s + t)) • u := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -u i * sq_sqrt ht
  have step := slope (x + √t • fun i => z (.inl i)) ((s / (s + t)) • u)
  rw [l2Norm_real_smul, abs_of_pos (div_pos hs total), ← mul_assoc, ← mul_div_assoc, inv_mul_eq_div, div_sqrt] at step
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, point] at hz ⊢
  linarith

end ConcreteGap.Gaussian
