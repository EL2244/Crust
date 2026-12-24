import Shared.Algebra.Groups.Subgroups
import Shared.Complexity.Computability.Search
import TwoRelators.Groups.Computing

/-!
# The consequences of enumerable relators are enumerable

A machine runs through all products of conjugates of relators, and compares each with the given word after cancellation.
-/

namespace TwoRelators

open Complexity FreeGroup Subgroup

variable {α : Type} [Coded α]

/-- The words over a finite alphabet can be listed, even if the alphabet is empty. -/
instance listable_words [Finite α] : Listable (List α) := by
  cases isEmpty_or_nonempty α
  · exact ⟨fun _ => [], by computable, fun | [] => ⟨0, rfl⟩ | a :: _ => isEmptyElim a⟩
  · infer_instance

/-- The elements of a normal closure are the products of conjugates of the relators and their inverses. -/
theorem mem_normalClosure_iff_product {ι β : Type} (r : ι → List (β × Bool)) (D : Set ι) (g : FreeGroup β) :
    g ∈ normalClosure ((fun i => mk (r i)) '' D) ↔ ∃ l : List (ι × Bool × List (β × Bool)), (∀ f ∈ l, f.1 ∈ D) ∧
      mk (l.flatMap fun f => f.2.2 ++ cond f.2.1 (r f.1) (invRev (r f.1)) ++ invRev f.2.2) = g := by
  constructor
  · intro h
    rw [normalClosure_eq_closure] at h
    induction h using closure_induction_left with
    | one => exact ⟨[], by simp, rfl⟩
    | mul_left x hx y _ ih =>
      obtain ⟨_, ⟨i, hi, rfl⟩, ⟨c⟩, rfl⟩ := hx
      obtain ⟨l, hl, rfl⟩ := ih
      exact ⟨(i, true, c) :: l, List.forall_mem_cons.2 ⟨hi, hl⟩, rfl⟩
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨_, ⟨i, hi, rfl⟩, c, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := FreeGroup.mk_surjective c
      obtain ⟨l, hl, rfl⟩ := ih
      rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
      exact ⟨(i, false, c) :: l, List.forall_mem_cons.2 ⟨hi, hl⟩, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact one_mem _
    | cons f l ih =>
      obtain ⟨hf, hl⟩ := List.forall_mem_cons.1 hl
      have : mk (r f.1) ∈ normalClosure ((fun i => mk (r i)) '' D) := subset_normalClosure ⟨_, hf, rfl⟩
      rw [List.flatMap_cons, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk]
      refine mul_mem (Normal.conj_mem inferInstance _ ?_ _) (ih hl)
      cases f.2.1
      exacts [inv_mem this, this]

/-- The words that follow from an enumerable set of relators form an enumerable set. -/
theorem isEnumerable_consequences [Listable (List (α × Bool))] {R : Set (List (α × Bool))} (hR : IsEnumerable R) :
    IsEnumerable {w : List (α × Bool) | FreeGroup.mk w ∈ normalClosure (FreeGroup.mk '' R)} := by
  classical
  obtain ⟨D, hD, hR⟩ := isEnumerable_iff.1 hR
  have relators : FreeGroup.mk '' R = (fun p => FreeGroup.mk p.1) '' D := by ext; simp [hR]
  simp only [relators, mem_normalClosure_iff_product Prod.fst, invRev]
  exact IsEnumerable.exists (IsDecidable.isEnumerable (by computable))

end TwoRelators
