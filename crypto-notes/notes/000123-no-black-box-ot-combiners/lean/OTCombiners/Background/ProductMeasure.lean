import Shared.Probability.Basic
import Shared.Probability.Part
/-!
# Infinitely many independent uniform samples

The oracle has infinitely many independent parts, each uniform in a finite set. To bound a mean, it is enough to fix all
but finitely many of them and to bound the finite average that remains.
-/
noncomputable section
namespace OTCombiners
open Function MeasureTheory
open ProbabilityTheory (uniformOn uniformOn_univ)

variable {ι : Type} {F : ι → Type} [∀ i, MeasurableSpace (F i)]

/-- Drawing the coordinates in `S` afresh does not change a product measure. -/
theorem measurePreserving_updateFinset [DecidableEq ι] (μ : ∀ i, Measure (F i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ι) : MeasurePreserving (fun x : (∀ i, F i) × ∀ i : S, F i => updateFinset x.1 S x.2)
      ((Measure.infinitePi μ).prod (.pi fun i : S => μ i)) (.infinitePi μ) := by
  refine ⟨measurable_updateFinset', Measure.eq_infinitePi μ fun T A hA => ?_⟩
  have box : (fun x : (∀ i, F i) × ∀ i : S, F i => updateFinset x.1 S x.2) ⁻¹' Set.pi T A =
      Set.pi ↑(T \ S) A ×ˢ Set.univ.pi fun i : S => if i.1 ∈ T then A i else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Subtype.forall]
    grind [updateFinset]
  rw [Measure.map_apply measurable_updateFinset' (.pi T.countable_toSet fun i _ => hA i), box, Measure.prod_prod,
    Measure.infinitePi_pi μ fun i _ => hA i, Measure.pi_pi,
    Finset.prod_coe_sort S fun i => μ i (if i ∈ T then A i else Set.univ)]
  simp only [apply_ite (μ _), measure_univ, Finset.prod_ite_mem]
  rw [mul_comm, Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]

variable [∀ i, MeasurableSingletonClass (F i)] [∀ i, Finite (F i)] [∀ i, Nonempty (F i)]

theorem integral_pi_uniformOn [Fintype ι] (f : (∀ i, F i) → ℝ) :
    ∫ x, f x ∂Measure.pi (fun _ => uniformOn Set.univ) = (unif (∀ i, F i)).ex f := by
  classical
  have (i : ι) := Fintype.ofFinite (F i)
  simp [integral_fintype, Law.ex_eq_sum_mass, mass_unif, Measure.real, uniformOn_univ]

variable [DecidableEq ι]

/-- A bound that holds for each way of fixing the coordinates outside `S` is a bound on the mean. -/
theorem le_integral_of_updateFinset {f : (∀ i, F i) → ℝ} (hf : Integrable f (.infinitePi fun _ => uniformOn Set.univ))
    (S : Finset ι) {c : ℝ} (h : ∀ x, c ≤ (unif (∀ i : S, F i)).ex fun ρ => f (updateFinset x S ρ)) :
    c ≤ ∫ x, f x ∂Measure.infinitePi fun _ => uniformOn Set.univ := by
  have afresh := measurePreserving_updateFinset (fun i => uniformOn (Set.univ : Set (F i))) S
  have both := afresh.integrable_comp_of_integrable hf
  rw [← afresh.map_eq, integral_map afresh.aemeasurable (afresh.map_eq.symm ▸ hf.1)]
  refine le_trans ?_ (integral_prod _ both).ge
  exact le_trans (by simp) <| integral_mono (integrable_const c) both.integral_prod_left fun x =>
    (h x).trans (integral_pi_uniformOn _).ge

/-- A bound that holds for each way of fixing all coordinates but one is a bound on the probability. -/
theorem measureReal_le_of_update {E : Set (∀ i, F i)} (hE : MeasurableSet E) (i : ι) {ε : ℝ}
    (h : ∀ x, (unif (F i)).pr (fun a => update x i a ∈ E) ≤ ε) :
    (Measure.infinitePi fun _ => uniformOn Set.univ).real E ≤ ε := by
  rw [← integral_indicator_one hE, ← neg_le_neg_iff, ← integral_neg]
  refine le_integral_of_updateFinset (((integrable_const 1).indicator hE).fun_neg) {i} fun x => ?_
  rw [Law.ex_neg, neg_le_neg_iff]
  refine le_of_eq_of_le ?_ (h x)
  rw [← pr_unif_comp (law_apply (K := fun j : ({i} : Finset ι) => F j) ⟨i, Finset.mem_singleton_self i⟩)]
  simp only [updateFinset_singleton]
  rfl

end OTCombiners
