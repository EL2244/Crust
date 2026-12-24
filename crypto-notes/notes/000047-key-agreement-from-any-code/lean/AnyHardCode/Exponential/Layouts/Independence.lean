import Shared.Probability.Concentration.Chernoff
import Shared.Probability.Independence

/-! # Independent labels on the columns -/

noncomputable section
namespace AnyHardCode.Labels
open Finset Real

variable {ι κ Λ : Type} {E₀ E : Λ → Prop} {i : ι} {D : Finset ι}

/-- Column `i` has a label in `E`, and the other columns of `D` have labels in `E₀`. -/
def Pattern (E₀ E : Λ → Prop) (i : ι) (D : Finset ι) (ω : ι → Λ) : Prop := E (ω i) ∧ ∀ j ∈ D, j ≠ i → E₀ (ω j)

theorem dependsOn_pattern (hi : i ∈ D) : DependsOn (Pattern E₀ E i D) D := fun ω ω' same => by
  simp +contextual only [Pattern, same, mem_coe, hi]

variable [Fintype ι] (μ : Law Λ)

/-- Events about disjoint sets of columns are independent. -/
theorem pr_forall_of_disjoint {T : Finset κ} {D : κ → Finset ι} {R : κ → (ι → Λ) → Prop}
    (disjoint : (T : Set κ).PairwiseDisjoint D) (depends : ∀ u ∈ T, DependsOn (R u) (D u)) :
    ((μ.iid ι).pr fun ω => ∀ u ∈ T, R u ω) = ∏ u ∈ T, (μ.iid ι).pr (R u) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert u T hu ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hu] at disjoint
    simp only [forall_mem_insert] at depends ⊢
    rw [prod_insert hu, ← ih disjoint.1 depends.2]
    refine Law.Indep.pr_and (Law.indep_pi_of_disjoint _ (· ∈ D u) depends.1 fun ω ω' same => ?_) id id
    exact pi_congr fun v => pi_congr fun hv => depends.2 v hv fun i hi => same i (disjoint_right.1 (disjoint.2 v hv) hi)

theorem le_pr_pattern {ℓ : ℕ} (hi : i ∈ D) (card : #D ≤ ℓ) : μ.pr E * μ.pr E₀ ^ ℓ ≤ (μ.iid ι).pr (Pattern E₀ E i D) := by
  classical
  calc _ ≤ μ.pr E * μ.pr E₀ ^ #(D.erase i) := by
        grw [pow_le_pow_of_le_one (μ.pr_nonneg _) (μ.pr_le_one _) ((card_erase_le (a := i)).trans card)]
    _ = ∏ j ∈ D, μ.pr (if j = i then E else E₀) := by
      rw [← mul_prod_erase D _ hi, ite_eq_left rfl, prod_eq_pow_card fun j hj => congrArg μ.pr (ite_eq_right (ne_of_mem_erase hj))]
    _ = _ := (Law.pr_pi_forall_mem (fun _ => μ) D _).symm.trans (Law.pr_congr _ fun ω => by grind [Pattern])

/-- A label is seldom given to twice as many columns as expected. -/
theorem pr_many_le (E : Λ → Prop) [DecidablePred E] {t : ℝ} (mean : Fintype.card ι * μ.pr E ≤ t / 2) :
    ((μ.iid ι).pr fun ω => t ≤ #{i | E (ω i)}) ≤ exp (-(t / 6)) := by
  have := (Law.subPoisson_count_iid μ (univ : Finset ι) E).twice mean (le_trans (by positivity) mean)
  rwa [show 2 * (t / 2) = t by ring, show t / 2 / 3 = t / 6 by ring] at this

end AnyHardCode.Labels
