import Mathlib

/-!
# Removing a transposition or a 3-cycle

A permutation other than the identity can be given one more fixed point by removing a transposition, and an even one by
removing a 3-cycle. The points that a permutation moves are its `support`.
-/

namespace WalkingOut
open Equiv Finset
variable {α : Type} {m o : Perm α}

/-- The move `m` shortens the offset `o` if it moves nothing that `o` fixes, and agrees with `o` at one of the points
that `o` moves, if there are any. -/
def Shortens (m o : Perm α) : Prop := (∀ a, o a = a → m a = a) ∧ ((∃ a, o a ≠ a) → ∃ a, o a ≠ a ∧ m a = o a)

theorem shortens_one : Shortens (1 : Perm α) 1 := ⟨fun _ _ => rfl, fun ⟨_, moved⟩ => (moved rfl).elim⟩

variable [DecidableEq α]

/-- The transposition of a moved point and its image shortens `o`. -/
theorem exists_swap_shortens (ne : o ≠ 1) : ∃ m : Perm α, m.IsSwap ∧ Shortens m o := by
  obtain ⟨a, moved⟩ : ∃ a, o a ≠ a := DFunLike.ne_iff.1 ne
  refine ⟨swap a (o a), ⟨a, o a, moved.symm, rfl⟩, fun b fixed => ?_, fun _ => ⟨a, moved, swap_apply_left ..⟩⟩
  grind [o.injective.eq_iff]

variable [Fintype α]

/-- What is left of the offset moves at least one point fewer. -/
theorem Shortens.card_support_le (h : Shortens m o) : #(m⁻¹ * o).support ≤ #o.support - 1 := by
  obtain ⟨inside, agrees⟩ := h
  have still_moved (b : α) : b ∈ (m⁻¹ * o).support ↔ o b ≠ m b := by simp [symm_apply_eq]
  by_cases moves : ∃ a, o a ≠ a
  · obtain ⟨a, moved, agrees⟩ := agrees moves
    rw [← card_erase_of_mem (Perm.mem_support.2 moved)]
    exact card_le_card fun b => by grind [Perm.mem_support]
  · rw [show (m⁻¹ * o).support = ∅ by grind]
    exact Nat.zero_le _

/-- An even permutation that moves at most two points is the identity, since a transposition is odd. -/
theorem eq_one_of_even_of_card_support_le (even : o ∈ alternatingGroup α) (few : #o.support ≤ 2) : o = 1 := by
  refine Perm.card_support_le_one.1 (Nat.le_of_lt_succ (few.lt_of_ne fun two => ?_))
  simp [(Perm.card_support_eq_two.1 two).sign_eq] at even

/-- So there is a 3-cycle through a point, its image and a third point that is moved. -/
theorem exists_threeCycle_shortens (even : o ∈ alternatingGroup α) (ne : o ≠ 1) :
    ∃ m : Perm α, m.IsThreeCycle ∧ Shortens m o := by
  obtain ⟨a, moved⟩ : ∃ a, o a ≠ a := DFunLike.ne_iff.1 ne
  obtain ⟨c, third, not_point, not_image⟩ : ∃ c, o c ≠ c ∧ c ≠ a ∧ c ≠ o a := by
    have many : #{a, o a} < #o.support :=
      card_le_two.trans_lt (not_le.1 (mt (eq_one_of_even_of_card_support_le even) ne))
    simpa using exists_mem_notMem_of_card_lt_card many
  refine ⟨swap a c * swap a (o a), Perm.isThreeCycle_swap_mul_swap_same not_point.symm moved.symm not_image,
    fun b fixed => ?_, fun _ => ⟨a, moved, ?_⟩⟩ <;> grind [Perm.mul_apply, o.injective.eq_iff]

end WalkingOut
