import Shared.Probability.Measure.Product

/-! # Independent coordinates: selecting, regrouping and resampling them -/

noncomputable section

open Set Function ProbabilityTheory

namespace MeasureTheory

variable {ι κ : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
variable [Fintype ι] [Fintype κ] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

namespace Measure

/-- Drawing one coordinate afresh leaves the law unchanged. -/
theorem pi_map_update [DecidableEq ι] (i : ι) : ((Measure.pi μ).prod (μ i)).map (fun p => update p.1 i p.2) = Measure.pi μ := by
  refine (pi_eq fun s hs => ?_).symm
  have box : (fun p : (∀ i, α i) × α i => update p.1 i p.2) ⁻¹' univ.pi s = univ.pi (update s i univ) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, forall_update_iff p.1 fun j a => a ∈ s j,
      forall_update_iff s fun j t => p.1 j ∈ t, mem_univ, true_and]
    exact and_comm
  rw [map_apply measurable_update' (.univ_pi hs), box, prod_prod, pi_pi, Fintype.prod_eq_prod_compl_mul i,
    Fintype.prod_eq_prod_compl_mul i, update_self, measure_univ, mul_one]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (by simpa using hj)])

variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]

/-- Distinct coordinates of an independent family are independent. -/
theorem pi_map_comp {e : κ → ι} (he : Injective e) :
    (Measure.pi fun _ : ι => ν).map (fun x k => x (e k)) = Measure.pi fun _ => ν :=
  ((iIndepFun_iff_map_fun_eq_pi_map fun k => (measurable_pi_apply (e k)).aemeasurable).1
    ((iIndepFun_pi (μ := fun _ : ι => ν) (X := fun _ b => b) fun _ => aemeasurable_id).precomp he)).trans
    (congrArg Measure.pi (funext fun k => (measurePreserving_eval (fun _ : ι => ν) (e k)).map_eq))

theorem pi_map_sumElim :
    ((Measure.pi fun _ : ι => ν).prod (Measure.pi fun _ : κ => ν)).map (fun p => Sum.elim p.1 p.2) = Measure.pi fun _ => ν :=
  (measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ κ => ν).map_eq

/-- A table of independent entries may be drawn row by row. -/
theorem pi_map_uncurry :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν).map (fun x (p : ι × κ) => x p.1 p.2) = Measure.pi fun _ => ν := by
  have h := infinitePi_map_curry_symm fun (_ : ι) (_ : κ) => ν
  simp only [infinitePi_eq_pi] at h
  exact h

end Measure

variable {μ}

theorem integral_pi_eval (i : ι) {f : α i → ℝ} (hf : Measurable f) : ∫ x, f (x i) ∂Measure.pi μ = ∫ y, f y ∂μ i :=
  integral_comp_eval hf.aestronglyMeasurable

/-- An integral may be taken over one coordinate first. -/
theorem integral_pi_update [DecidableEq ι] (i : ι) {f : (∀ i, α i) → ℝ} (mf : Measurable f) (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂Measure.pi μ = ∫ x, ∫ y, f (update x i y) ∂μ i ∂Measure.pi μ := by
  rw [← Measure.pi_map_update μ i] at hf
  conv_lhs => rw [← Measure.pi_map_update μ i, integral_map measurable_update'.aemeasurable mf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable measurable_update')

theorem integrable_and_integral_pi_prod {f : ∀ i, α i → ℝ} (_ : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) (μ i))
    (t : Finset ι) : Integrable (fun x : ∀ i, α i => ∏ i ∈ t, f i (x i)) (Measure.pi μ) ∧
      ∫ x, ∏ i ∈ t, f i (x i) ∂Measure.pi μ = ∏ i ∈ t, ∫ y, f i y ∂μ i := by
  classical
  have all (u : ι → ℝ) : ∏ i ∈ t, u i = ∏ i, if i ∈ t then u i else 1 := by simp
  simp only [all]
  exact ⟨.fintype_prod_dep (f := fun i y => if i ∈ t then f i y else 1) fun i => by by_cases h : i ∈ t <;> simp [h, hf],
    (integral_fintype_prod_eq_prod fun i y => if i ∈ t then f i y else 1).trans
      (Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ t <;> simp [h])⟩

end MeasureTheory
