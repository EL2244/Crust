import Mathlib

/-! # Iterating a map of a finite set

If f maps a set of at most n elements into itself, then its iterate e = f^(n!) satisfies e ∘ e = e, and e is the identity
if f is injective. -/

namespace TractableCSP
open Function
variable {α : Type} [Finite α] {n : ℕ}

theorem iterate_factorial_idem (small : Nat.card α ≤ n) (f : α → α) (a : α) :
    f^[n.factorial] (f^[n.factorial] a) = f^[n.factorial] a := by
  -- Two of the first n + 1 iterates of a are equal, so from then on they repeat with a period that divides n!.
  obtain ⟨i, j, lt, le, same⟩ : ∃ i j, i < j ∧ j ≤ n ∧ f^[i] a = f^[j] a := by
    by_contra! distinct
    have := Nat.card_le_card_of_injective (fun i : Fin (n + 1) => f^[i] a) fun i j same =>
      le_antisymm (not_lt.1 fun h => distinct j i h i.is_le same.symm) (not_lt.1 fun h => distinct i j h j.is_le same)
    rw [Nat.card_fin] at this
    omega
  have period : IsPeriodicPt f (j - i) (f^[i] a) := by
    rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel lt.le, same]
  have late := (period.trans_dvd (Nat.dvd_factorial (n := n) (by omega) (by omega))).apply_iterate (n.factorial - i)
  rwa [← iterate_add_apply, Nat.sub_add_cancel ((lt.le.trans le).trans n.self_le_factorial)] at late

theorem iterate_factorial_of_injective (small : Nat.card α ≤ n) {f : α → α} (injective : Injective f) (a : α) :
    f^[n.factorial] a = a :=
  injective.iterate _ (iterate_factorial_idem small f a)

omit [Finite α] in
/-- The first of the n! steps can be split off. -/
theorem iterate_factorial_eq (f : α → α) (a : α) : f^[n.factorial] a = f^[n.factorial - 1] (f a) :=
  (congrFun (iterate_pred_comp_of_pos f n.factorial_pos) a).symm

end TractableCSP
