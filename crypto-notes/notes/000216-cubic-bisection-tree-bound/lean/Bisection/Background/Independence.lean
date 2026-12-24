import Mathlib

/-! # Independent variables

Two rules for a product of probability measures: some of the variables can be drawn again, and so functions of disjoint
sets of variables are independent. -/

open MeasureTheory Measure ProbabilityTheory

namespace Bisection

variable {ι κ α X Y : Type} [MeasurableSpace α] [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_comp_right (e : κ → ι) : Measurable fun x : ι → α => x ∘ e :=
  Measurable.of_eval fun k => measurable_pi_apply (e k)

theorem measurable_piecewise (s : Set ι) [DecidablePred (· ∈ s)] :
    Measurable fun p : (ι → α) × (ι → α) => s.piecewise p.2 p.1 :=
  Measurable.of_eval fun i => .ite (.const (i ∈ s)) measurable_snd.eval measurable_fst.eval

variable (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- The variables in `s` can be drawn again. -/
theorem infinitePi_map_piecewise (s : Set ι) [DecidablePred (· ∈ s)] :
    ((infinitePi μ).prod (infinitePi μ)).map (fun p => s.piecewise p.2 p.1) = infinitePi μ := by
  refine eq_infinitePi μ fun t A hA => ?_
  have box : (fun p : (ι → α) × (ι → α) => s.piecewise p.2 p.1) ⁻¹' Set.pi t A =
      Set.pi (t.filter (· ∉ s)) A ×ˢ Set.pi (t.filter (· ∈ s)) A := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Set.piecewise]
    grind
  rw [map_apply (measurable_piecewise s) (.pi t.countable_toSet fun i _ => hA i), box, prod_prod,
    infinitePi_pi μ fun i _ => hA i, infinitePi_pi μ fun i _ => hA i, Finset.prod_filter_not_mul_prod_filter]

/-- Functions of disjoint sets of variables are independent. -/
theorem indepFun_of_dependsOn {f : (ι → α) → X} {g : (ι → α) → Y} {s t : Set ι} (mf : Measurable f) (mg : Measurable g)
    (hf : DependsOn f s) (hg : DependsOn g t) (apart : Disjoint s t) : IndepFun f g (infinitePi μ) := by
  classical
  rw [indepFun_iff_map_prod_eq_prod_map_map mf.aemeasurable mg.aemeasurable, map_prod_map _ _ mf mg]
  conv_lhs => rw [← infinitePi_map_piecewise μ t, map_map (mf.prodMk mg) (measurable_piecewise t)]
  refine congrArg (Measure.map · _) (funext fun p => Prod.ext (hf fun i hi => ?_) (hg fun i hi => ?_))
  · exact Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.1 apart hi)
  · exact Set.piecewise_eq_of_mem _ _ _ hi

end Bisection
