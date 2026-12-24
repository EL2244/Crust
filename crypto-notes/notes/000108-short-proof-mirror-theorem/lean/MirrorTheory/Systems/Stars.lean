import MirrorTheory.Systems.Rigid
/-!
# From rigid sets back to equations

Any rigid sets come from a system: pick a root in each set, and prescribe its difference from every other point of the set.
-/
noncomputable section
open Finset
open Fintype (card)

namespace MirrorTheory.Glued
variable {G V ι : Type} [Group G] [Fintype V] [Fintype ι] (X : Glued G V ι)

theorem exists_stars (onto : X.part.Surjective) : ∃ (e : ℕ) (S : System G V (Fin e)), X.Describes S ∧ S.IsAcyclic := by
  classical
  choose root hroot using onto
  obtain ⟨e, ⟨leaf⟩⟩ : ∃ e, Nonempty (Fin e ≃ {a // a ∉ Set.range root}) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  let S : System G V (Fin e) :=
    { tail := fun i => leaf i
      head := fun i => root (X.part (leaf i))
      const := fun i => (X.offset (root (X.part (leaf i))))⁻¹ * X.offset (leaf i) }
  have h : X.Describes S := by
    refine .of_edges root hroot (fun i => (hroot _).symm) (fun a => ?_) fun i => (mul_inv_cancel_left _ _).symm
    by_cases ha : a ∈ Set.range root
    · obtain ⟨j, rfl⟩ := ha
      rw [hroot]
    · simpa [S] using S.reachable_tail_head (leaf.symm ⟨a, ha⟩)
  refine ⟨e, S, h, h.isAcyclic_iff.2 ?_⟩
  rw [add_comm, ← Fintype.card_sum]
  exact Fintype.card_congr
    (((Equiv.ofInjective root (Function.LeftInverse.injective hroot)).sumCongr leaf).trans (Equiv.sumCompl _))

theorem exists_system [Fintype G] [Nontrivial G] [DecidableEq ι] (hX : X.NonDegenerate) (onto : X.part.Surjective) {p : ℕ}
    (hp : card V = p) :
    ∃ (e : ℕ) (S : System G (Fin p) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧ (∀ A ∈ S.components, ∃ j, #A = #(X.points j)) ∧
      S.distinctSolutions = X.noCollision * (card G : ℝ) ^ p / (card G : ℝ) ^ e := by
  have name : Fin p ≃ V := (Fintype.equivFinOfCardEq hp).symm
  let Y : Glued G (Fin p) ι := ⟨X.part ∘ name, X.offset ∘ name⟩
  obtain ⟨e, S, h, acyclic⟩ := Y.exists_stars (onto.comp name.surjective)
  refine ⟨e, S, acyclic, h.nonDegenerate_iff.2 fun a b part offset => name.injective (hX _ _ part offset), fun A hA => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := h.mem_components.1 hA
    exact ⟨j, card_equiv name (by simp [Y])⟩
  · rw [System.distinctSolutions, h.card_solutions acyclic, Fintype.card_fin, Fintype.card_fin, noCollision]
    congr 2
    exact Law.pr_congr _ fun g => name.injective_comp (X.throw g)

end MirrorTheory.Glued
