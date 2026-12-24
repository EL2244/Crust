import Shared.Quantum.Circuits.Measuring

/-!
# Circuits side by side

Circuits that act on separate registers produce a product state, and measuring it gives independent outcomes.
-/

noncomputable section
namespace QuantumOracleQueries
open Matrix Function Shared.Quantum

variable {I : Type} [Fintype I] {κ : I → Type}

/-- The vector in which register `i` holds `ψ i`. -/
def productKet (ψ : ∀ i, Ket (κ i → Bool)) : Ket ((Σ i, κ i) → Bool) := fun z => ∏ i, ψ i (z ∘ Embedding.sigmaMk i)

variable [∀ i, Fintype (κ i)]

theorem productKet_zeros : productKet (fun i => (zeros : Ket (κ i → Bool))) = zeros := by
  ext z
  simp only [productKet, zeros, ket_apply, Fintype.prod_boole]
  exact if_congr ⟨fun h => funext fun p => congrFun (h p.1) p.2, fun h i => h ▸ rfl⟩ rfl rfl

variable [DecidableEq I] [∀ i, DecidableEq (κ i)]

theorem onWires_mulVec_productKet (i : I) (U : Op (κ i → Bool)) (ψ : ∀ i, Ket (κ i → Bool)) :
    onWires (Embedding.sigmaMk i) U *ᵥ productKet ψ = productKet (update ψ i (U *ᵥ ψ i)) := by
  unfold productKet
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  rw [onWires_mulVec_mul]
  · exact funext fun z => congrArg _ (Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)])
  · exact fun v z => Finset.prod_congr rfl fun j hj => congrArg _
      (overwrite_comp_of_disjoint _ _ _ fun _ _ same => Finset.ne_of_mem_erase hj (congrArg Sigma.fst same).symm)

/-- Applying `U i` to register `i`, for each `i` in a list. -/
theorem prod_onWires_mulVec_zeros (U : ∀ i, Op (κ i → Bool)) {l : List I} (distinct : l.Nodup) :
    (l.map fun i => onWires (Embedding.sigmaMk i) (U i)).prod *ᵥ zeros =
      productKet fun i => if i ∈ l then U i *ᵥ zeros else zeros := by
  induction l with
  | nil => simp [productKet_zeros]
  | cons i l ih =>
    rw [List.nodup_cons] at distinct
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih distinct.2, onWires_mulVec_productKet]
    refine congrArg productKet (funext fun j => ?_)
    obtain rfl | other := eq_or_ne j i
    · rw [update_self, ite_eq_right distinct.1, ite_eq_left List.mem_cons_self]
    · simp only [update_of_ne other, List.mem_cons, other, false_or]

/-- Measuring a product state gives independent outcomes. -/
theorem pr_pi_eq_outcomeProb {ψ : ∀ i, Ket (κ i → Bool)} (h : ∀ i, IsState (ψ i)) (E : ((Σ i, κ i) → Bool) → Prop) :
    ((Law.pi fun i => (h i).law).map fun x p => x p.1 p.2).pr E = outcomeProb (productKet ψ) E := by
  have := Classical.decPred E
  rw [← outcomeProb_comp_equiv _ _ (Equiv.piCurry fun _ _ => Bool).symm, outcomeProb_eq, Law.pr_map, Law.pr_eq_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => if_congr Iff.rfl ?_ rfl
  rw [Law.mass_pi, Function.comp_apply, productKet, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => ((h i).pr_law _).trans (outcomeProb_single _ _)

end QuantumOracleQueries
