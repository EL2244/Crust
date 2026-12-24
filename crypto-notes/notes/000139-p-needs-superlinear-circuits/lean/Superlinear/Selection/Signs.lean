import Superlinear.Definitions
import Superlinear.Indicator
import Shared.Complexity.Math.F2
import Shared.Probability.Fourier.Cube

/-! # Guessing a matching, with signs that add up to one (Definition 9.1 and Step 1 of Lemma 9.2)

A few items, at left vertices of a bipartite graph, are to be sent to distinct right vertices. A sum that guessed a
matching would be multiplied by the number of matchings. So it guesses a nonempty *set* of edges at each item, with a
sign. In an expander some edge can be added or removed freely, and then everything cancels except a total of 1.

The left vertices are `V`, the right vertices are `R`, and the edge `i` of `v` leads to `edge v i`. Unlike the paper, we
do not count it as a collision if two edges of the same left vertex lead to the same right vertex. -/

noncomputable section
namespace Superlinear
open Complexity Finset
variable {V I R : Type}

/-- Some vertex of `A` has a neighbor that it shares with no other vertex of `A`. -/
def HasUniqueNeighbor (edge : V → I → R) (A : Finset V) : Prop :=
  ∃ v ∈ A, ∃ i, ∀ u ∈ A, ∀ j, edge u j = edge v i → u = v

/-- A selection marks some of the eight edges at each left vertex. It is a matching (the paper says *injective*) if
the edges selected at different left vertices lead to different right vertices. -/
def IsMatching (edge : V → Fin 8 → R) (p : V → Word 8) : Prop :=
  ∀ u i v j, p u i = 1 → p v j = 1 → edge u i = edge v j → u = v

/-- The sign at one left vertex is minus if it selects a positive even number of edges. -/
def selectionParity (x : Word 8) : F2 := if x = 0 then 0 else 1 + ∑ i, x i

/-- **Definition 9.1.** The sign of the selection `p` for the set `A`. It is zero unless `p` is a matching with edges at
exactly the vertices of `A`. -/
def selectionSign [Fintype V] (edge : V → Fin 8 → R) (A : V → Prop) (p : V → Word 8) : ℝ :=
  𝟙[IsMatching edge p ∧ ∀ v, A v ↔ p v ≠ 0] * ∏ v, bitSign (selectionParity (p v))

/-- One of the selected edges, in the paper the first. The item travels along this one. -/
def chosenEdge (x : Word 8) : Fin 8 := Function.invFun x 1

theorem chosenEdge_selected {x : Word 8} (h : x ≠ 0) : x (chosenEdge x) = 1 :=
  Function.invFun_eq ((Function.ne_iff.1 h).imp fun _ => F2.eq_one_of_ne_zero)

variable {edge : V → Fin 8 → R} {p : V → Word 8}

/-- Along their chosen edges, the items arrive at distinct right vertices. -/
theorem IsMatching.chosen_injective (h : IsMatching edge p) {u v : V} (hu : p u ≠ 0) (hv : p v ≠ 0)
    (same : edge u (chosenEdge (p u)) = edge v (chosenEdge (p v))) : u = v :=
  h _ _ _ _ (chosenEdge_selected hu) (chosenEdge_selected hv) same

variable [Fintype V]

theorem of_selectionSign_ne_zero {A : V → Prop} (h : selectionSign edge A p ≠ 0) :
    IsMatching edge p ∧ ∀ v, A v ↔ p v ≠ 0 :=
  by_contra fun no => h (by rw [selectionSign, ind_neg no, zero_mul])

theorem abs_selectionSign_le (edge : V → Fin 8 → R) (A : V → Prop) (p : V → Word 8) :
    |selectionSign edge A p| ≤ 1 := by
  rw [selectionSign, ← bitSign_sum, abs_mul, abs_bitSign, abs_ind, mul_one]
  exact ind_le_one _

/-! ## The signs add up to 1 -/

namespace Cancellation
variable [DecidableEq V] {A : Finset V} {v : V} {i : Fin 8}

/-- `p` is a matching with edges at exactly the vertices of `A`, except that `v` may have edges or not. -/
def FreeAt (edge : V → Fin 8 → R) (A : Finset V) (v : V) (p : V → Word 8) : Prop :=
  IsMatching edge p ∧ ∀ u ≠ v, (u ∈ A ↔ p u ≠ 0)

/-- The paper's `H`. It is like the sign of a selection, but every edge at `v` counts as -1, and `v` may have none. -/
def freeSign (edge : V → Fin 8 → R) (A : Finset V) (v : V) (p : V → Word 8) : ℝ :=
  𝟙[FreeAt edge A v p] * (bitSign (∑ j, p v j) * ∏ u ∈ univ.erase v, bitSign (selectionParity (p u)))

/-- It is the difference between the signs without and with `v`. -/
theorem selectionSign_eq_sub (hv : v ∈ A) (p : V → Word 8) :
    selectionSign edge (· ∈ A) p = selectionSign edge (· ∈ A.erase v) p - freeSign edge A v p := by
  have withV : (IsMatching edge p ∧ ∀ u, u ∈ A ↔ p u ≠ 0) ↔ FreeAt edge A v p ∧ p v ≠ 0 := by
    unfold FreeAt
    grind
  have withoutV : (IsMatching edge p ∧ ∀ u, u ∈ A.erase v ↔ p u ≠ 0) ↔ FreeAt edge A v p ∧ p v = 0 := by
    simp only [FreeAt, mem_erase]
    grind
  rw [selectionSign, selectionSign, withV, withoutV, ← mul_prod_erase univ _ (mem_univ v), selectionParity]
  by_cases empty : p v = 0 <;> simp [freeSign, empty, bitSign_add]

/-- Adds the edge `i` of the vertex `v` to a selection, or removes it. -/
def toggle (v : V) (i : Fin 8) (p : V → Word 8) : V → Word 8 := fun u j => p u j + if u = v ∧ j = i then 1 else 0

theorem toggle_involutive (v : V) (i : Fin 8) : Function.Involutive (toggle v i) := fun _ =>
  funext fun _ => funext fun _ => CharTwo.add_cancel_right _ _

theorem toggle_of_ne {u : V} (other : u ≠ v) : toggle v i p u = p u := funext fun j => by simp [toggle, other]

variable (hv : v ∈ A) (unique : ∀ u ∈ A, ∀ j, edge u j = edge v i → u = v)
include hv unique

/-- The edge to a unique neighbor collides with no other. -/
theorem FreeAt.toggled (h : FreeAt edge A v p) : FreeAt edge A v (toggle v i p) := by
  have selected {u : V} {j : Fin 8} (hj : toggle v i p u j = 1) : u ∈ A ∧ ((u = v ∧ j = i) ∨ p u j = 1) := by
    by_cases new : u = v ∧ j = i
    · exact ⟨new.1 ▸ hv, .inl new⟩
    have old : p u j = 1 := by simpa only [toggle, ite_eq_right new, add_zero] using hj
    by_cases hu : u = v
    · exact ⟨hu ▸ hv, .inr old⟩
    · exact ⟨(h.2 u hu).2 fun zero => by simp [zero] at old, .inr old⟩
  refine ⟨fun u j u' j' hj hj' same => ?_, fun u hu => by rw [toggle_of_ne hu]; exact h.2 u hu⟩
  obtain ⟨hu, ⟨rfl, rfl⟩ | old⟩ := selected hj
  · exact (unique u' (selected hj').1 j' same.symm).symm
  obtain ⟨-, ⟨rfl, rfl⟩ | old'⟩ := selected hj'
  · exact unique u hu j same
  · exact h.1 u j u' j' old old' same

/-- So adding or removing it only changes the sign. -/
theorem freeSign_toggle (p : V → Word 8) : freeSign edge A v (toggle v i p) = -freeSign edge A v p := by
  have same : FreeAt edge A v (toggle v i p) ↔ FreeAt edge A v p :=
    ⟨fun h => toggle_involutive v i p ▸ h.toggled hv unique, fun h => h.toggled hv unique⟩
  have parity : ∑ j, toggle v i p v j = ∑ j, p v j + 1 := by simp [toggle, sum_add_distrib]
  unfold freeSign
  rw [same, parity, prod_congr rfl fun u hu => by rw [toggle_of_ne (mem_erase.1 hu).1], bitSign_add, bitSign_one]
  ring

end Cancellation

open Cancellation in
/-- A vertex with a unique neighbor can be left out, since the differences between the two signs cancel in pairs. -/
theorem sum_selectionSign_erase [DecidableEq V] {_ : Fintype (V → Word 8)} {A : Finset V} {v : V} {i : Fin 8}
    (hv : v ∈ A) (unique : ∀ u ∈ A, ∀ j, edge u j = edge v i → u = v) :
    ∑ p, selectionSign edge (· ∈ A) p = ∑ p, selectionSign edge (· ∈ A.erase v) p := by
  have cancel : ∑ p, freeSign edge A v (toggle v i p) = ∑ p, freeSign edge A v p :=
    Equiv.sum_comp ((toggle_involutive v i).toPerm _) (freeSign edge A v)
  simp only [freeSign_toggle hv unique, sum_neg_distrib] at cancel
  simp only [selectionSign_eq_sub hv, sum_sub_distrib]
  linarith

/-- **Step 1 of Lemma 9.2.** If every nonempty subset of `A` has a unique neighbor, the signs add up to 1. -/
theorem sum_selectionSign {_ : Fintype (V → Word 8)} (A : Finset V)
    (h : ∀ B ⊆ A, B.Nonempty → HasUniqueNeighbor edge B) : ∑ p, selectionSign edge (· ∈ A) p = 1 := by
  classical
  induction A using Finset.eraseInduction with | H A ih
  rcases A.eq_empty_or_nonempty with rfl | nonempty
  · rw [Fintype.sum_eq_single (0 : V → Word 8) fun p hp => ?_]
    · simp [selectionSign, IsMatching, selectionParity]
    · by_contra nonzero
      exact hp (funext fun v => by simpa using (of_selectionSign_ne_zero nonzero).2 v)
  · obtain ⟨v, hv, i, unique⟩ := h A subset_rfl nonempty
    rw [sum_selectionSign_erase hv unique]
    exact ih v hv fun B hB => h B (hB.trans (erase_subset _ _))

end Superlinear
