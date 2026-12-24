import Mathlib

/-!
# A binary counter

The value of a counter `x` is `Nat.ofBits x`, with the lowest bit first. Adding one changes the lowest zero to a one
and clears the bits below it. That is easy to check, one bit at a time.
-/

namespace RigidMatrices

open Finset

variable {l : ℕ} {x y : Fin l → Bool}

/-- `y` is `x` plus one. The position `t` is the lowest zero of `x`. -/
def IsSuccessor (x y : Fin l → Bool) : Prop :=
  ∃ t : Fin l, x t = false ∧ y t = true ∧ ∀ i : Fin l, (i.val < t → x i = true ∧ y i = false) ∧ (t.val < i → y i = x i)

theorem ofBits_injective (e : Nat.ofBits x = Nat.ofBits y) : x = y :=
  funext fun i => by simpa using congrArg (·.testBit i) e

theorem IsSuccessor.ofBits_eq (h : IsSuccessor x y) : Nat.ofBits y = Nat.ofBits x + 1 := by
  obtain ⟨t, zero, one, others⟩ := h
  induction l with
  | zero => exact t.elim0
  | succ l ih =>
    rw [Nat.ofBits_succ, Nat.ofBits_succ, Function.comp_def, Function.comp_def]
    cases t using Fin.cases with
    | zero => simp [zero, one, fun i : Fin l => (others i.succ).2 (by simp)]
    | succ t =>
      rw [ih (x := fun i => x i.succ) (y := fun i => y i.succ) t zero one fun i => by simpa using others i.succ]
      simp [(others 0).1 (by simp)]
      omega

/-- Every value but the last has a successor. -/
theorem exists_isSuccessor (lt : Nat.ofBits x < Nat.ofBits y) : ∃ z, IsSuccessor x z := by
  obtain ⟨i, hi⟩ : ∃ i, x i = false := by
    by_contra! ones
    exact lt.not_ge (Nat.le_of_testBit (by simp_all +contextual [Nat.testBit_ofBits]))
  obtain ⟨t, zero, least⟩ := exists_min_image {i | x i = false} Fin.val ⟨i, by simpa⟩
  simp only [mem_filter, mem_univ, true_and] at zero least
  exact ⟨fun i => if i.val ≤ t then i = t else x i, t, zero, by simp, fun i => by have := least i; grind⟩

end RigidMatrices
