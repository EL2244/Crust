import Mathlib

/-! # Sums over families of numbers of given lengths

A contraction is such a sum. The operations on networks rename its variables, or hand each variable to the only node
that reads it. -/

namespace Superlinear
open Finset
variable {X X' V : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype V] [DecidableEq V]

/-- All families of numbers in which the member `x` has `n x` bits. A member with no bits is 0. -/
abbrev box (n : X → ℕ) : Finset (X → ℕ) := Fintype.piFinset fun x => range (2 ^ n x)

theorem card_box (n : X → ℕ) : (box n).card = 2 ^ ∑ x, n x := by simp [Fintype.card_piFinset, prod_pow_eq_pow_sum]

/-- Renaming the variables. -/
theorem sum_box_rename (e : X ≃ X') (n : X' → ℕ) (f : (X → ℕ) → ℝ) :
    ∑ y ∈ box fun x => n (e x), f y = ∑ y ∈ box n, f fun x => y (e x) :=
  sum_equiv (e.piCongrLeft' fun _ => ℕ) (by simp [e.surjective.forall]) (by simp)

/-- Suppose that every variable has an owner, and that the factor `f v` reads only the variables of `v`. Then each
owner can sum over its own variables. -/
theorem prod_sum_owned (owner : X → V) (n : X → ℕ) (f : V → (X → ℕ) → ℝ)
    (own : ∀ v y y', (∀ x, owner x = v → y x = y' x) → f v y = f v y') :
    ∏ v, ∑ y ∈ box (fun x => if owner x = v then n x else 0), f v y = ∑ y ∈ box n, ∏ v, f v y := by
  rw [prod_univ_sum]
  -- The families of the owners are zero outside their own variables, so they fit together into one family.
  refine sum_nbij' (fun Y x => Y (owner x) x) (fun y v x => if owner x = v then y x else 0) ?joined ?split ?back
    (by simp) fun Y _ => prod_congr rfl fun v _ => own v _ _ fun x owned => by rw [owned]
  all_goals simp only [Fintype.mem_piFinset, mem_range]
  case joined => exact fun Y fits x => by simpa using fits (owner x) x
  case split =>
    intro y fits v x
    split_ifs
    exacts [fits x, by omega]
  case back =>
    refine fun Y fits => funext fun v => funext fun x => ?_
    have fits := fits v x
    split_ifs at fits ⊢ with owned
    exacts [by rw [owned], by omega]

end Superlinear
