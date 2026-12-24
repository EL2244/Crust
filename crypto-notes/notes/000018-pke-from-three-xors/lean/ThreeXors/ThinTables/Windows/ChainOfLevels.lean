import Mathlib
import ThreeXors.Pads.Tree.ShapeOfTree

/-! # Filtrations

Definition 18.6 and Lemma 18.7. The sharing of Section 20 goes down a chain of smaller and smaller sets of coordinates,
which has to fit the depths of the nodes (`Levels`). In the set system of the tree, the unions of the lowest tiers form
such a chain (`shapeLevels`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

/-- A filtration of a set system (Definition 18.6): a chain `∅ = low 0 ⊆ low 1 ⊆ … ⊆ low B = univ`, with the depth `dep
b` at which paths enter `low b`. The last three fields are the paper's (Inner), (Leaf) and (Start). -/
structure Levels (σ : System Nd C X) : Type where
  /-- The length of the filtration. -/
  B : ℕ
  /-- The sets of the chain. -/
  low : ℕ → Finset X
  /-- Paths enter `low b` at this depth. -/
  dep : ℕ → ℕ
  low_zero : low 0 = ∅
  low_mono : Monotone low
  low_top : low B = univ
  dep_top : dep B = 0
  dep_le : ∀ b, dep b ≤ σ.last
  /-- Until a path enters `low b`, all of that set is below its node. -/
  inner : ∀ b ν, σ.depth ν < dep b → low b ⊆ σ.below ν
  /-- When it enters, nothing else is below the node. -/
  leaf : ∀ b ν, σ.depth ν = dep b → σ.below ν ⊆ low b
  /-- Where a path enters `low (b + 1)`, the set of its node meets that set only within `low b`. -/
  start : ∀ b ν, σ.depth ν = dep (b + 1) → σ.la ν ⊆ (low (b + 1))ᶜ ∪ low b

namespace Levels

variable {σ : System Nd C X} (Λ : Levels σ) {b : ℕ} {ν : Nd}

/-- The set of a node of depth less than `dep b` contains `low b` (Lemma 18.7). -/
theorem low_subset_la (h : σ.depth ν < Λ.dep b) : Λ.low b ⊆ σ.la ν := (Λ.inner b ν h).trans subset_union_right

/-- At the depth `dep b`, the set of a node lies within its path and `low b` (Lemma 18.7). -/
theorem la_subset (h : σ.depth ν = Λ.dep b) : σ.la ν ⊆ σ.path ν ∪ Λ.low b := union_subset_union_right (Λ.leaf b ν h)

/-- At the depth `dep b`, the part of the set of a node outside `low b` lies on its path. -/
theorem la_sdiff_low_subset (h : σ.depth ν = Λ.dep b) : σ.la ν \ Λ.low b ⊆ σ.path ν :=
  sdiff_le_iff'.2 (Λ.la_subset h)

/-- The condition (Start), in the form in which the paper states it. -/
theorem la_inter_low_subset (h : σ.depth ν = Λ.dep (b + 1)) : σ.la ν ∩ Λ.low (b + 1) ⊆ Λ.low b := fun _ hx =>
  (mem_union.1 (Λ.start b ν h (mem_inter.1 hx).1)).resolve_left fun hc => mem_compl.1 hc (mem_inter.1 hx).2

theorem low_subset_succ (b : ℕ) : Λ.low b ⊆ Λ.low (b + 1) := Λ.low_mono b.le_succ

end Levels

open Classical in
/-- The filtration of the tree (Theorem 18.14(b)): `low b` consists of the coordinates in the tiers below b. The map
`floor` gives the segment of each coordinate. -/
noncomputable def shapeLevels {τ : Shape} (floor : X → τ.Floor) (label : X → C.Label)
    (col : X → τ.Node → ∀ φ, Fin (τ.cols φ)) : Levels (Shape.system floor label col) where
  B := 2 * τ.half
  low b := {x | (floor x).1 < b}
  dep b := (2 * τ.half - b) * τ.steps
  low_zero := filter_false_of_mem fun _ _ => Nat.not_lt_zero _
  low_mono _ _ h := monotone_filter_right _ fun _ _ hx => hx.trans_le h
  low_top := filter_true_of_mem fun x _ => (floor x).1.2
  dep_top := by simp
  dep_le b := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  -- A node of depth d is in the tier B − 1 − d / steps. The three conditions compare this tier with b.
  inner b ν h x hx := by
    have := (Nat.div_lt_iff_lt_mul τ.steps_pos).2 h
    have := (mem_filter.1 hx).2
    rw [Shape.mem_system_below, Shape.Below]
    simp only [Shape.system_depth] at *
    omega
  leaf b ν h x hx := by
    rw [Shape.mem_system_below, Shape.Below, show ν.1.length = _ from h, Nat.mul_div_cancel _ τ.steps_pos] at hx
    exact (mem_filter_univ x).2 (by omega)
  start b ν h x hx := by
    replace h : ν.1.length = _ := h
    simp only [System.la, mem_union, Shape.mem_system_path, Shape.mem_system_below, Shape.Below, mem_compl,
      mem_filter_univ] at hx ⊢
    rcases hx with ⟨μ, T, hμ, -⟩ | hx
    · have := (Nat.div_lt_iff_lt_mul τ.steps_pos).2 (hμ.length_lt.trans_eq h)
      have : ((floor x).1 : ℕ) + _ + 1 = _ := hμ.block
      omega
    · rw [h, Nat.mul_div_cancel _ τ.steps_pos] at hx
      omega

@[simp] theorem shapeLevels_B {τ : Shape} (floor : X → τ.Floor) (label : X → C.Label)
    (col : X → τ.Node → ∀ φ, Fin (τ.cols φ)) : (shapeLevels floor label col).B = 2 * τ.half := rfl

end Pke.IndependentFactors
