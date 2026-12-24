import Shared.Algebra.Groups.Alternating
import Shared.Algebra.Groups.Subgroups

/-!
# Consequences of the simplicity of the alternating group
-/

open Equiv Equiv.Perm Finset

variable {α : Type*} [DecidableEq α] [Fintype α] {N : Subgroup (Perm α)}

/-- On five or more points, a nontrivial subgroup that the alternating group normalizes contains the alternating group. -/
theorem Equiv.Perm.alternatingGroup_le_of_conj_mem (hN : ∀ σ ∈ N, ∀ τ ∈ alternatingGroup α, τ * σ * τ⁻¹ ∈ N)
    (h5 : 5 ≤ Fintype.card α) (hne : N ≠ ⊥) : alternatingGroup α ≤ N := by
  have : (N.subgroupOf (alternatingGroup α)).Normal := ⟨fun σ hσ τ => hN σ hσ τ τ.2⟩
  refine Subgroup.subgroupOf_eq_top.1 <|
    (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by simpa using h5)).resolve_left fun e => ?_
  -- Otherwise an element of `N` commutes with every 3-cycle, as the commutator is even and lies in `N`.
  obtain ⟨σ, hσ, h1⟩ := N.bot_or_exists_ne_one.resolve_left hne
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by simpa [Equiv.ext_iff] using h1
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.1 (show 1 < #({σ a, a}ᶜ : Finset α) by rw [card_compl, card_pair ha]; omega)
  simp only [mem_compl, mem_insert, mem_singleton, not_or] at hb hc
  have hτ := (isThreeCycle_threeCycle (Ne.symm hb.2) (Ne.symm hc.2) hbc).mem_alternatingGroup
  have h : σ⁻¹ * (threeCycle a b c * σ * (threeCycle a b c)⁻¹) = 1 :=
    Subgroup.disjoint_def.1 (Subgroup.subgroupOf_eq_bot.1 e) (N.mul_mem (N.inv_mem hσ) (hN σ hσ _ hτ))
      (by simp [mem_alternatingGroup.1 hτ])
  rw [inv_mul_eq_one, eq_mul_inv_iff_mul_eq] at h
  simpa [threeCycle_apply (Ne.symm hb.2) (Ne.symm hc.2) hbc, ha, Ne.symm hb.1, Ne.symm hc.1, hb.2]
    using DFunLike.congr_fun h a

namespace alternatingGroup

theorem exists_not_commute (h4 : 4 ≤ Fintype.card α) : ∃ g h : alternatingGroup α, g * h ≠ h * g := by
  obtain ⟨x⟩ : Nonempty (Fin 4 ↪ α) := Function.Embedding.nonempty_of_card_le (by simpa using h4)
  refine ⟨⟨threeCycle (x 0) (x 1) (x 2), by simp [threeCycle]⟩, ⟨threeCycle (x 0) (x 1) (x 3), by simp [threeCycle]⟩,
    fun e => ?_⟩
  simpa [threeCycle, swap_apply_def] using congrArg (fun g : alternatingGroup α => g.1 (x 0)) e

end alternatingGroup
