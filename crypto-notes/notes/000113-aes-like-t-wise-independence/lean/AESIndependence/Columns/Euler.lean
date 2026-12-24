import Mathlib

/-!
# Euler tours

In a digraph in which as many edges enter each vertex as leave it, some permutation `π` takes each edge to an edge that
continues it. Its cycles are closed walks. If two of them meet in a vertex they can be spliced there, so we may assume
that all the edges into a vertex lie on the same cycle.
-/

noncomputable section
namespace AESIndependence.Columns
open Equiv Finset

variable {P C : Type} [Fintype P]

/-- `S` is a union of cycles of `π`. -/
def Invariant (π : Perm P) (S : P → Prop) : Prop := ∀ p, S (π p) ↔ S p

/-- A permutation leaves a set as often as it enters it, so it cannot cross the boundary just once. -/
theorem invariant_of_all_but_one {π : Perm P} {S : P → Prop} (q : P) (h : ∀ p ≠ q, S (π p) ↔ S p) : Invariant π S := by
  classical
  have balance : ∑ p, ((if S (π p) then 1 else 0) - (if S p then 1 else 0) : ℤ) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp π fun p => if S p then (1 : ℤ) else 0, sub_self]
  rw [Fintype.sum_eq_single q fun p ne => by simp only [h p ne, sub_self]] at balance
  intro p
  obtain rfl | ne := eq_or_ne p q
  · by_cases a : S (π p) <;> by_cases b : S p <;> simp [a, b] at balance ⊢
  · exact h p ne

/-- **Euler's theorem**, with one tour for each component. -/
theorem exists_euler_tours [DecidableEq C] (head tail : P → C) (balanced : ∀ c, #{p | head p = c} = #{p | tail p = c}) :
    ∃ π : Perm P, (∀ p, tail (π p) = head p) ∧ ∀ S, Invariant π S → ∀ p q, head p = head q → S p → S q := by
  classical
  have fibres (c : C) : {p // head p = c} ≃ {p // tail p = c} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using balanced c)
  obtain ⟨π, continues, fewest⟩ := Set.exists_min_image {π : Perm P | ∀ p, tail (π p) = head p}
    (fun π => {S | Invariant π S}.ncard) (Set.toFinite _) ⟨_, ofFiberEquiv_map fibres⟩
  refine ⟨π, continues, fun S invariant p q same inside => by_contra fun outside => ?_⟩
  have ne : p ≠ q := fun e => outside (e ▸ inside)
  -- Splice the cycles of `p` and `q`. Then `S` is no longer invariant, and no new set is.
  refine (fewest (π * swap p q) fun r => (continues _).trans ?_).not_gt
    (Set.ncard_lt_ncard ⟨fun T (spliced : Invariant _ T) => ?_, fun all => ?_⟩ (Set.toFinite _))
  · rw [swap_apply_def]; split_ifs with a b <;> simp only [*]
  · have others (r : P) (a : r ≠ p) (b : r ≠ q) : T (π r) ↔ T r := by
      simpa only [Perm.mul_apply, swap_apply_of_ne_of_ne a b] using spliced r
    have both : Invariant π fun r => T r ∧ S r := invariant_of_all_but_one p fun r a => by
      obtain rfl | b := eq_or_ne r q
      · simp only [invariant r, outside, and_false]
      · exact and_congr (others r a b) (invariant r)
    refine invariant_of_all_but_one q fun r b => ?_
    obtain rfl | a := eq_or_ne r p
    · simpa only [invariant r, inside, and_true] using both r
    · exact others r a b
  · have spliced : S ((π * swap p q) p) := (all invariant p).2 inside
    rw [Perm.mul_apply, swap_apply_left] at spliced
    exact outside ((invariant q).1 spliced)

end AESIndependence.Columns
