import Shared.Algebra.Groups.Permutations

/-!
# The sign of a permutation that is built from others

In particular, a permutation of bit strings that ignores one bit is even.
-/

open Finset

namespace Equiv.Perm

variable {α β : Type*} {p : α → Prop} [DecidablePred p]

/-- The extended permutations are those that move only points of the subset. -/
theorem mem_range_ofSubtype_iff_forall {σ : Perm α} :
    σ ∈ (ofSubtype : Perm (Subtype p) →* Perm α).range ↔ ∀ a, σ a ≠ a → p a := by
  refine ⟨fun ⟨τ, e⟩ a h => not_not.1 fun ha => h (e ▸ ofSubtype_apply_of_not_mem τ ha), fun h => ?_⟩
  refine ⟨σ.subtypePerm fun a => ?_, ofSubtype_subtypePerm _ h⟩
  by_cases e : σ a = a
  · rw [e]
  · exact iff_of_true (h _ (σ.injective.ne e)) (h a e)

variable [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- A homomorphism that sends transpositions to transpositions keeps the sign. -/
theorem sign_map_of_isSwap (f : Perm α →* Perm β) (h : ∀ a b, a ≠ b → (f (swap a b)).IsSwap) (σ : Perm α) :
    sign (f σ) = sign σ :=
  swap_induction_on σ (by simp) fun τ a b hab ih => by
    rw [map_mul, sign_mul, sign_mul, ih, (h a b hab).sign_eq, sign_swap hab]

theorem sign_prodCongr (σ : Perm α) (τ : Perm β) :
    sign (σ.prodCongr τ) = sign σ ^ Fintype.card β * sign τ ^ Fintype.card α := by
  rw [show σ.prodCongr τ = prodCongrLeft (fun _ => σ) * prodCongrRight fun _ => τ from Equiv.ext fun _ => rfl, sign_mul,
    sign_prodCongrLeft, sign_prodCongrRight, prod_const, prod_const, card_univ, card_univ]

/-- A permutation that ignores a coordinate with an even number of values is even. -/
theorem sign_prodCongr_refl (σ : Perm α) (h : Even (Fintype.card β)) : sign (σ.prodCongr (Equiv.refl β)) = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [sign_prodCongr, sign_refl, one_pow, mul_one, hk, pow_add]
  rcases Int.units_eq_one_or (sign σ ^ k) with e | e <;> simp [e]

end Equiv.Perm
