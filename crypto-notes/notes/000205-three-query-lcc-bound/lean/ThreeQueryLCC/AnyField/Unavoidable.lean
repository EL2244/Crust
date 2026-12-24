import Mathlib

/-!
# Two rainbow sets with a common label (Lemma 11.4)

Suppose that every large set of colored edges contains a rainbow set of some kind. Then a set about twice as large
contains two of them that share a label and no color. The lemma is used twice: for two cycles with a common vertex, and
for two cancelling combinations with a common third index.
-/

namespace ThreeQueryLCC.AnyField

open Finset

variable {E K V : Type} {color : E → K} {N : ℝ} {P Q : Finset E → Prop} {Z Z' : Finset E}

/-- The elements of `Z` have distinct colors. -/
abbrev Rainbow (color : E → K) (Z : Finset E) : Prop := Set.InjOn color Z

/-- Every set of more than `N` elements contains a nonempty rainbow set with the property `P`. -/
def Unavoidable (color : E → K) (N : ℝ) (P : Finset E → Prop) : Prop :=
  ∀ H : Finset E, N < #H → ∃ Z ⊆ H, Z.Nonempty ∧ Rainbow color Z ∧ P Z

theorem Unavoidable.mono (h : Unavoidable color N P) (hPQ : ∀ Z, P Z → ∃ Y ⊆ Z, Y.Nonempty ∧ Q Y) :
    Unavoidable color N Q := fun H hH =>
  let ⟨Z, hZ, _, rainbow, hP⟩ := h H hH
  let ⟨Y, hY, nonempty, hQ⟩ := hPQ Z hP
  ⟨Y, hY.trans hZ, nonempty, rainbow.mono (coe_subset.2 hY), hQ⟩

variable [DecidableEq E]

theorem Rainbow.union (h : Rainbow color Z) (h' : Rainbow color Z') (ne : ∀ e ∈ Z, ∀ e' ∈ Z', color e ≠ color e') :
    Disjoint Z Z' ∧ Rainbow color (Z ∪ Z') := by
  have disjoint : Disjoint Z Z' := disjoint_left.2 fun e he he' => ne e he e he' rfl
  rw [Rainbow, coe_union, Set.injOn_union (disjoint_coe.2 disjoint)]
  exact ⟨disjoint, h, h', ne⟩

/-- `Y` is the union of two disjoint sets that have the property `P` and share a label. -/
def LinkedPair (label : E → V) (P : Finset E → Prop) (Y : Finset E) : Prop :=
  ∃ Z Z', Y = Z ∪ Z' ∧ Disjoint Z Z' ∧ P Z ∧ P Z' ∧ ∃ e ∈ Z, ∃ e' ∈ Z', label e = label e'

/-- **Lemma 11.4.** Many elements have the last color of one rainbow set and the first color of another. Two of these
elements share a label. Take a set that ends with the earlier one and a set that begins with the later one. -/
theorem Unavoidable.linkedPair [LinearOrder K] [Fintype V] (h : Unavoidable color N P) (label : E → V)
    (proper : ∀ e e', color e = color e' → label e = label e' → e = e') :
    Unavoidable color (2 * N + Fintype.card V) (LinkedPair label P) := by
  classical
  intro H hH
  obtain ⟨extreme, mem_extreme⟩ : ∃ extreme : (K → K → Prop) → Finset E, ∀ {r e}, e ∈ extreme r ↔
      e ∈ H ∧ ∃ Z ⊆ H, Rainbow color Z ∧ P Z ∧ e ∈ Z ∧ ∀ e' ∈ Z, r (color e') (color e) :=
    ⟨fun r => {e ∈ H | ∃ Z ⊆ H, Rainbow color Z ∧ P Z ∧ e ∈ Z ∧ ∀ e' ∈ Z, r (color e') (color e)}, mem_filter⟩
  have few (r : K → K → Prop) (hr : ∀ Z : Finset E, Z.Nonempty → ∃ e ∈ Z, ∀ e' ∈ Z, r (color e') (color e)) :
      #(H \ extreme r) ≤ N := by
    by_contra! many
    obtain ⟨Z, hZ, nonempty, rainbow, hP⟩ := h _ many
    obtain ⟨e, he, hre⟩ := hr Z nonempty
    have := mem_sdiff.1 (hZ he)
    exact this.2 (mem_extreme.2 ⟨this.1, Z, hZ.trans sdiff_subset, rainbow, hP, he, hre⟩)
  have many : #(univ : Finset V) < #(extreme (· ≤ ·) ∩ extreme (· ≥ ·)) := by
    have cover (A B : Finset E) : (#H : ℝ) ≤ #(H \ A) + #(H \ B) + #(A ∩ B) := by
      have := card_le_card (show H ⊆ H \ A ∪ H \ B ∪ A ∩ B from fun e => by simp; tauto)
      exact_mod_cast this.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_univ, ← Nat.cast_lt (α := ℝ)]
    linarith [few (· ≤ ·) fun Z => exists_max_image Z color, few (· ≥ ·) fun Z => exists_min_image Z color,
      cover (extreme (· ≤ ·)) (extreme (· ≥ ·))]
  obtain ⟨e, last, e', first, lt, same⟩ :
      ∃ e ∈ extreme (· ≤ ·), ∃ e' ∈ extreme (· ≥ ·), color e < color e' ∧ label e = label e' := by
    obtain ⟨e, he, e', he', ne, same⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to many (f := label) fun _ _ => by simp
    rw [mem_inter] at he he'
    rcases lt_or_gt_of_ne fun eq => ne (proper e e' eq same) with lt | lt
    exacts [⟨e, he.1, e', he'.2, lt, same⟩, ⟨e', he'.1, e, he.2, lt, same.symm⟩]
  obtain ⟨-, Z, hZ, rainbow, hP, he, before⟩ := mem_extreme.1 last
  obtain ⟨-, Z', hZ', rainbow', hP', he', after⟩ := mem_extreme.1 first
  obtain ⟨disjoint, union⟩ := rainbow.union rainbow' fun f hf f' hf' =>
    (((before f hf).trans_lt lt).trans_le (after f' hf')).ne
  exact ⟨Z ∪ Z', union_subset hZ hZ', ⟨e, mem_union_left _ he⟩, union,
    Z, Z', rfl, disjoint, hP, hP', e, he, e', he', same⟩

end ThreeQueryLCC.AnyField
