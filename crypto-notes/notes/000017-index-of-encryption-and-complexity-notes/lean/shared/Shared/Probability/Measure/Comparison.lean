import Shared.Probability.PMF
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Measure.Definitions

/-!
# Products, conditioning, independence and the standard laws, in Mathlib's terms

Each of these notions for a `Law` is Mathlib's notion for the corresponding measure.
-/

open MeasureTheory

namespace Law

variable {Ω α β ι : Type*} {A : ι → Type*}

theorem toPMF_unifOn (s : Finset α) (h : s.Nonempty) : (unifOn s h).toPMF = PMF.uniformOfFinset s h := by
  classical
  refine PMF.ext fun a => ?_
  rw [toPMF_apply, mass_unifOn, PMF.uniformOfFinset_apply]
  split_ifs
  · rw [one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 h.card_pos), ENNReal.ofReal_natCast]
  · exact ENNReal.ofReal_zero

variable [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem toPMF_toMeasure_apply (μ : Law α) (s : Set α) : μ.toPMF.toMeasure s = ENNReal.ofReal (μ.pr (· ∈ s)) := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, toPMF_toOuterMeasure]

theorem toPMF_toMeasure_inj {μ ν : Law α} : μ.toPMF.toMeasure = ν.toPMF.toMeasure ↔ μ = ν :=
  (PMF.toMeasure_injective.comp toPMF_injective).eq_iff

theorem toPMF_toMeasure_prod (μ : Law α) (ν : Law β) :
    (μ.prod ν).toPMF.toMeasure = μ.toPMF.toMeasure.prod ν.toPMF.toMeasure := by
  refine (Measure.prod_eq fun s t _ _ => ?_).symm
  simp only [toPMF_toMeasure_apply]
  rw [← ENNReal.ofReal_mul (μ.pr_nonneg _), ← pr_prod_and]
  rfl

theorem toPMF_toMeasure_pi [Fintype ι] (μ : ∀ i, Law (A i)) :
    (pi μ).toPMF.toMeasure = Measure.pi fun i => (μ i).toPMF.toMeasure := by
  refine (Measure.pi_eq fun s _ => ?_).symm
  simp only [toPMF_toMeasure_apply, Set.mem_univ_pi]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (μ i).pr_nonneg _, pr_pi_forall μ fun i => (· ∈ s i)]

theorem toPMF_toMeasure_cond (μ : Law α) {E : α → Prop} (h : 0 < μ.pr E) :
    (μ.cond E).toPMF.toMeasure = ProbabilityTheory.cond μ.toPMF.toMeasure {a | E a} := by
  refine Measure.ext fun s hs => ?_
  rw [ProbabilityTheory.cond_apply' hs]
  simp only [toPMF_toMeasure_apply]
  rw [pr_cond h, ENNReal.ofReal_div_of_pos h, ENNReal.div_eq_inv_mul]
  rfl

theorem toPMF_toMeasure_coin (p : unitInterval) :
    (coin p).toPMF.toMeasure = ProbabilityTheory.bernoulliMeasure true false p := by
  refine Measure.ext_of_measureReal_singleton fun b => ?_
  rw [toPMF_toMeasure_real]
  refine (mass_coin p.2.1 p.2.2 b).trans ?_
  cases b <;> simp

theorem toPMF_toMeasure_binomial (n : ℕ) (p : unitInterval) :
    (binomial n p).toPMF.toMeasure = ProbabilityTheory.binomial n p := by
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  rw [toPMF_toMeasure_real, ProbabilityTheory.binomial_real_singleton, mul_assoc]
  exact mass_binomial p.2.1 p.2.2 n k

variable [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem indep_iff_indepFun (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    μ.Indep X Y ↔ ProbabilityTheory.IndepFun X Y μ.toPMF.toMeasure := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  simp only [PMF.toMeasure_map _ μ.toPMF .of_discrete, ← toPMF_map, ← toPMF_toMeasure_prod, toPMF_toMeasure_inj, Indep]

theorem mutuallyIndep_iff_iIndepFun [Fintype ι] (μ : Law Ω) (X : ∀ i, Ω → A i) :
    μ.MutuallyIndep X ↔ ProbabilityTheory.iIndepFun X μ.toPMF.toMeasure := by
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun _ => Measurable.of_discrete.aemeasurable]
  simp only [PMF.toMeasure_map _ μ.toPMF .of_discrete, ← toPMF_map, ← toPMF_toMeasure_pi, toPMF_toMeasure_inj,
    MutuallyIndep]

/-- The statistical distance between two laws is that between their measures. -/
theorem statDist_toPMF_toMeasure (μ ν : Law Ω) : μ.toPMF.toMeasure.statDist ν.toPMF.toMeasure = statDist μ ν := by
  simp only [Measure.statDist, toPMF_toMeasure_real]
  exact Function.Surjective.iSup_comp (f := fun (s : {s : Set Ω // MeasurableSet s}) a => a ∈ s.1)
    (fun E => ⟨⟨{a | E a}, .of_discrete⟩, rfl⟩) fun E => |μ.pr E - ν.pr E|

end Law
