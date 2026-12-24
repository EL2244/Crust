import Shared.Algebra.Representations.Young.Tuples
import Shared.Algebra.Representations.Young.Dimensions

/-! # The symmetric group has no small representations but the trivial one and the sign

This file also carries the Specht modules over to the permutations of any finite set. -/

noncomputable section

open Finset Matrix Equiv StandardTableau

namespace UnitaryRep

variable {n : ℕ} {μ : YoungDiagram} {α m : Type*} [Fintype m] [DecidableEq m]

/-- The partition with one column gives the sign. -/
theorem specht_of_colLen_eq (hμ : μ.card = n) (h : μ.colLen 0 = n) (g : Perm (Fin n)) :
    specht n μ g = ((Perm.sign g : ℤ) : ℂ) • 1 := by
  obtain ⟨ν, rfl⟩ : ∃ ν : YoungDiagram, ν.transpose = μ := ⟨_, μ.transpose_transpose⟩
  rw [YoungDiagram.card_transpose] at hμ
  obtain ⟨U, hU, hiso, -⟩ := equivalent_specht_transpose hμ
  simpa [signTwist_apply, specht_of_rowLen_eq hμ (by simpa using h), ← Matrix.mul_assoc, hiso] using
    congrArg (Uᴴ * ·) (hU g).symm

/-- A Specht module for the permutations of a set that is numbered by `e`. -/
def spechtOn (e : α ≃ Fin n) (μ : YoungDiagram) : UnitaryRep (Perm α) (OfShape n μ) :=
  (specht n μ).comp e.permCongrHom.toMonoidHom

theorem spechtOn_apply (e : α ≃ Fin n) (g : Perm α) : spechtOn e μ g = specht n μ (e.permCongr g) := rfl

theorem isCompleteFamily_spechtOn (e : α ≃ Fin n) : IsCompleteFamily fun μ : YoungDiagram.ofCard n => spechtOn e μ :=
  (isCompleteFamily_specht n).comp _

variable [Fintype α] [DecidableEq α] {ρ : UnitaryRep (Perm α) m}

/-- The multiplicities on tuples do not depend on the names of the points. -/
theorem multiplicity_spechtOn_tuples (e : α ≃ Fin n) (t : ℕ) :
    multiplicity (spechtOn e μ) (ofMulAction (Perm α) (Fin t ↪ α)) = multiplicity (specht n μ) (tuples n t) := by
  rw [← Nat.cast_inj (R := ℂ), multiplicity_eq, multiplicity_eq, Fintype.card_congr e.permCongr]
  refine congrArg (· / _) (Fintype.sum_equiv e.permCongr _ _ fun g => congrArg (· * _) ?_)
  rw [character_ofMulAction, character_ofMulAction]
  refine congrArg _ (card_bij' (fun x _ => x.trans e.toEmbedding) (fun x _ => x.trans e.symm.toEmbedding)
    (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by ext; simp) fun x _ => by ext; simp)
  all_goals refine mem_filter.2 ⟨mem_univ _, Function.Embedding.ext fun i => ?_⟩
  · have h : g (x i) = x i := DFunLike.congr_fun (mem_filter.1 hx).2 i
    show e (g (e.symm (e (x i)))) = e (x i)
    rw [e.symm_apply_apply, h]
  · exact e.eq_symm_apply.2 (DFunLike.congr_fun (mem_filter.1 hx).2 i)

/-- On `n ≥ 5` points, an irreducible representation is trivial, or is the sign, or has dimension at least `n - 1`. -/
theorem IsIrreducible.trivial_or_sign_or_le (hρ : ρ.IsIrreducible) (h5 : 5 ≤ Fintype.card α) :
    (∀ g, ρ g = 1) ∨ (∀ g, ρ g = ((Perm.sign g : ℤ) : ℂ) • 1) ∨ Fintype.card α - 1 ≤ Fintype.card m := by
  obtain ⟨⟨μ, hmem⟩, h⟩ := (isCompleteFamily_spechtOn (Fintype.equivFin α)).exists_equivalent hρ
  have hμ := YoungDiagram.mem_ofCard.1 hmem
  have hcard := (card_ofShape hμ).symm.trans h.card_eq
  obtain ⟨U, hU, -, hUU⟩ := h
  have key (g) : ρ g = U * specht _ μ ((Fintype.equivFin α).permCongr g) * Uᴴ := by
    rw [← spechtOn_apply, ← hU g, Matrix.mul_assoc, hUU, mul_one]
  by_cases hrow : μ.rowLen 0 = Fintype.card α
  · exact .inl fun g => by rw [key, specht_of_rowLen_eq hμ hrow, Matrix.mul_one, hUU]
  by_cases hcol : μ.colLen 0 = Fintype.card α
  · refine .inr (.inl fun g => ?_)
    rw [key, specht_of_colLen_eq hμ hcol, Perm.sign_permCongr, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
  · have := μ.card_sub_one_le_numTableaux (by omega) (by omega) (by omega)
    exact .inr (.inr (by omega))

/-- On `n ≥ 5` points, a nonzero invariant subspace has a fixed vector, or a vector on which the group acts by the sign,
or dimension at least `n - 1`. -/
theorem IsInvariant.card_sub_one_le_finrank {W : Submodule ℂ (m → ℂ)} (hW : ρ.IsInvariant W) (h0 : W ≠ ⊥)
    (h5 : 5 ≤ Fintype.card α) (hfix : ∀ v ∈ W, (∀ g, ρ g *ᵥ v = v) → v = 0)
    (hsign : ∀ v ∈ W, (∀ g, ρ g *ᵥ v = ((Perm.sign g : ℤ) : ℂ) • v) → v = 0) :
    Fintype.card α - 1 ≤ Module.finrank ℂ W := by
  obtain ⟨k, σ, hσ, V, hV, hiso, hmem⟩ := hW.exists_irreducible h0
  have := hσ.nonempty
  have hinj : Function.Injective V.mulVecLin := fun v w h => by simpa [hiso] using congrArg (Vᴴ *ᵥ ·) h
  have hne : V *ᵥ 1 ≠ 0 := fun h => one_ne_zero (hinj (h.trans (mulVec_zero V).symm))
  obtain h | h | h := hσ.trivial_or_sign_or_le h5
  · exact absurd (hfix _ (hmem 1) fun g => by rw [mulVec_mulVec, hV g, h, Matrix.mul_one]) hne
  · refine absurd (hsign _ (hmem 1) fun g => ?_) hne
    rw [mulVec_mulVec, hV g, h, Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
  · rw [← (LinearMap.finrank_range_of_inj hinj).trans (Module.finrank_fintype_fun_eq_card ℂ)] at h
    exact h.trans (Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact hmem v))

end UnitaryRep
