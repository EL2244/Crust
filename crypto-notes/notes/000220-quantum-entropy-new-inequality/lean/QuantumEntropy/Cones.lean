import QuantumEntropy.Inequality

/-!
# Pippenger's question, and the two cones (Corollary 1.2)

With more than 28 systems, the others are ignored. A linear inequality that holds for all states holds on the closure too.
-/

noncomputable section
namespace QuantumEntropy
open Finset

theorem card_system : Fintype.card System = 28 := by decide +kernel

theorem states_are_basic : StatesAreBasic := fun _ _ _ ρ => ρ.basic

/-- Our inequality for the systems `name x`, as a linear form in the entropies. -/
def penalizedForm {α : Type} [DecidableEq α] (C : ℝ) (name : System → α) : (Finset α → ℝ) →ₗ[ℝ] ℝ where
  toFun S := penalizedZY C fun X => S (X.image name)
  map_add' S T := by
    simp only [penalizedZY, ZY, info, condInfo, condEntropy, penalty, Pi.add_apply, sum_sub_distrib, sum_add_distrib]
    ring
  map_smul' c S := by
    simp only [penalizedZY, ZY, info, condInfo, condEntropy, penalty, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
      RingHom.id_apply]
    ring

theorem basic_inequalities_are_incomplete : BasicInequalitiesAreIncomplete := by
  intro n many
  obtain ⟨name⟩ : Nonempty (System ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by rwa [card_system, Fintype.card_fin])
  refine ⟨penalizedForm (10 ^ 5) name, fun ρ => ?_, fun follows => ?_⟩
  · obtain ⟨ω, hω⟩ := ρ.exists_restriction name.injective
    exact (inequality_holds ω).trans_eq (congrArg _ (funext hω))
  · have : Nonempty System := ⟨original .a⟩
    obtain ⟨back, inverse⟩ := name.injective.hasLeftInverse
    have restricts : (fun X : Finset System => vamosTable (fun i => (back i).1) (X.image name)) = vamosTable Sigma.fst := by
      ext X
      simp only [vamosTable, image_image, Function.comp_def, inverse _]
    have absurd : 0 ≤ penalizedZY _ _ := follows _ (basic_vamosTable fun i => (back i).1)
    rw [restricts, penalizedZY_vamosTable] at absurd
    linarith

/-- A continuous inequality that holds for all states holds on the quantum entropy cone. -/
theorem nonneg_on_quantumCone {n : ℕ} {L : (Finset (Fin n) → ℝ) → ℝ} (continuous : Continuous L)
    (holds : ∀ ρ : State (Fin n), 0 ≤ L ρ.entropy) {S : Finset (Fin n) → ℝ} (mem : S ∈ quantumCone n) : 0 ≤ L S :=
  closure_minimal (t := {S | 0 ≤ L S}) (Set.range_subset_iff.2 holds) (isClosed_le continuous_const continuous) mem

theorem quantumCone_subset_basicCone (n : ℕ) : quantumCone n ⊆ basicCone n := fun _ mem =>
  { empty := (Set.EqOn.closure (f := (· ∅)) (Set.forall_mem_range.2 (·.basic.empty)) (by fun_prop) continuous_const) mem
    strong_subadditivity X Y Z xy xz yz :=
      nonneg_on_quantumCone (L := (condInfo · X Y Z)) (by fun_prop [condInfo, condEntropy])
        (·.basic.strong_subadditivity X Y Z xy xz yz) mem
    weak_monotonicity X Y Z xy xz yz :=
      nonneg_on_quantumCone (L := fun S => condEntropy S X Y + condEntropy S X Z) (by fun_prop [condEntropy])
        (·.basic.weak_monotonicity X Y Z xy xz yz) mem }

theorem cones_differ : ConesDiffer := fun n many =>
  let ⟨L, holds, new⟩ := basic_inequalities_are_incomplete n many
  ⟨quantumCone_subset_basicCone n,
    fun sub => new fun _ basic => nonneg_on_quantumCone L.continuous_of_finiteDimensional holds (sub basic)⟩

end QuantumEntropy
