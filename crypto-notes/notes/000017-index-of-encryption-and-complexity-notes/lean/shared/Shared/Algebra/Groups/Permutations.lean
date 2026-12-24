import Shared.Algebra.Groups.Defs

/-!
# Products of transpositions

A permutation that moves `m` points is a product of fewer than `m` transpositions, and the transpositions along the edges of a
connected graph generate the symmetric group.
-/

open Finset

namespace Equiv.Perm

variable {α : Type*} {σ τ : Perm α} {x y : α}

variable [DecidableEq α]

/-! ## The support -/

section Support

variable [Fintype α]

theorem card_support_mul_le (σ τ : Perm α) : #(σ * τ).support ≤ #σ.support + #τ.support :=
  (card_le_card (support_mul_le σ τ)).trans (card_union_le _ _)

/-- A permutation that moves `m` points is a product of at most `m - 1` transpositions. -/
theorem exists_list_isSwap (σ : Perm α) :
    ∃ w : List (Perm α), w.length ≤ #σ.support - 1 ∧ (∀ τ ∈ w, τ.IsSwap) ∧ w.prod = σ := by
  induction hn : #σ.support using Nat.strong_induction_on generalizing σ with | _ n ih => ?_
  by_cases h : σ = 1
  · exact ⟨[], by simp [h]⟩
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mt support_eq_empty_iff.1 h)
  have hlt := card_support_swap_mul (mem_support.1 hx)
  have := two_le_card_support_of_ne_one h
  obtain ⟨w, hl, hw, e⟩ := ih _ (hn ▸ hlt) _ rfl
  exact ⟨swap x (σ x) :: w, by rw [List.length_cons]; omega,
    List.forall_mem_cons.2 ⟨⟨_, _, (mem_support.1 hx).symm, rfl⟩, hw⟩, by simp [e]⟩

end Support

/-! ## Generating the symmetric group -/

theorem eq_top_of_forall_swap_mem [Finite α] {H : Subgroup (Perm α)} (h : ∀ x y, swap x y ∈ H) : H = ⊤ :=
  H.eq_top_iff'.2 fun σ => swap_induction_on σ H.one_mem fun _ x y _ hτ => H.mul_mem (h x y) hτ

/-- "The transposition of `x` and `y` lies in `H`" is an equivalence relation. -/
theorem equivalence_swap_mem (H : Subgroup (Perm α)) : Equivalence fun x y => swap x y ∈ H where
  refl x := swap_self x ▸ H.one_mem
  symm h := by rwa [swap_comm]
  trans := SubmonoidClass.swap_mem_trans H

/-- The transpositions along the edges of a connected graph generate the symmetric group. -/
theorem eq_top_of_swap_connected [Finite α] {H : Subgroup (Perm α)}
    (h : ∀ x y, Relation.ReflTransGen (fun x y => swap x y ∈ H) x y) : H = ⊤ :=
  eq_top_of_forall_swap_mem fun x y => by
    induction h x y with
    | refl => exact (equivalence_swap_mem H).refl x
    | tail _ h ih => exact (equivalence_swap_mem H).trans ih h

/-- The adjacent transpositions generate the symmetric group. -/
theorem closure_swap_castSucc_succ (n : ℕ) :
    Subgroup.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) = ⊤ :=
  Subgroup.closure_eq_top_of_mclosure_eq_top (mclosure_swap_castSucc_succ n)

end Equiv.Perm
