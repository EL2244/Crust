import Mathlib

/-!
# The three directions of a tensor

The directions are the residues modulo 3. An argument about the direction `j` calls the other two `j + 1` and `j + 2`, and
so is made only once.
-/

namespace TriangleKeys.Appendix
open Finset

variable {α : Type} (j : Fin 3) (x y z : α)

@[simp] theorem next_next : j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 := by decide +revert

theorem forall_directions {p : Fin 3 → Prop} : (∀ k, p k) ↔ p j ∧ p (j + 1) ∧ p (j + 2) := by
  refine ⟨fun all => ⟨all _, all _, all _⟩, fun ⟨_, _, _⟩ k => ?_⟩
  have three : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 := by decide
  rcases three j k with rfl | rfl | rfl <;> assumption

theorem exists_directions {p : Fin 3 → Prop} : (∃ k, p k) ↔ p j ∨ p (j + 1) ∨ p (j + 2) := by
  rw [← not_iff_not, not_exists, forall_directions j, not_or, not_or]

theorem sum_directions [AddCommMonoid α] (f : Fin 3 → α) : ∑ k, f k = f j + f (j + 1) + f (j + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft j), Fin.sum_univ_three]
  simp

/-- The triple with `x` in the direction `j`, and `y` and `z` in the next two directions. -/
def cyclic (k : Fin 3) : α := if k = j then x else if k = j + 1 then y else z

@[simp] theorem cyclic_first : cyclic j x y z j = x := ite_eq_left rfl

@[simp] theorem cyclic_second : cyclic j x y z (j + 1) = y := by fin_cases j <;> rfl

@[simp] theorem cyclic_third : cyclic j x y z (j + 2) = z := by fin_cases j <;> rfl

theorem cyclic_eq_iff {e : Fin 3 → α} : cyclic j x y z = e ↔ x = e j ∧ y = e (j + 1) ∧ z = e (j + 2) := by
  rw [funext_iff, forall_directions j, cyclic_first, cyclic_second, cyclic_third]

theorem cyclic_add_one : cyclic (j + 1) x y z = cyclic j z x y := by simp [cyclic_eq_iff]

theorem cyclic_add_two : cyclic (j + 2) x y z = cyclic j y z x := by simp [cyclic_eq_iff]

/-- A vector of levels, one for each direction. It names a component of a graded tensor. -/
abbrev Levels : Type := Fin 3 → ℕ

/-- The vectors of levels with the sum `d`. -/
def simplex (d : ℕ) : Finset Levels := Nat.antidiagonalTuple 3 d

theorem mem_simplex {d : ℕ} {e : Levels} : e ∈ simplex d ↔ ∑ j, e j = d := Nat.mem_antidiagonalTuple

theorem simplex_nonempty (d : ℕ) : (simplex d).Nonempty := ⟨![d, 0, 0], mem_simplex.2 rfl⟩

theorem sum_simplex (d : ℕ) (F : Levels → ℝ) :
    ∑ e ∈ simplex d, F e = ∑ u ∈ range (d + 1), ∑ v ∈ range (d + 1 - u), F (cyclic j u v (d - u - v)) := by
  rw [sum_sigma', eq_comm]
  refine sum_nbij' (fun s => cyclic j s.1 s.2 (d - s.1 - s.2)) (fun e => ⟨e j, e (j + 1)⟩) ?_ ?_ (by simp) ?_ fun _ _ => rfl
  all_goals
    intro _
    simp only [mem_sigma, mem_range, mem_simplex, sum_directions j, cyclic_eq_iff, cyclic_first, cyclic_second, cyclic_third,
      true_and]
    omega

end TriangleKeys.Appendix
