import AnyHardCode.Definitions.Advice
import Shared.Complexity.PermGroups

/-! # The product action

In Maróti's first case a point is a tuple of `r` subsets of a set of size `m`. The tuples whose `i`-th subset contains `a` make
up a *cell*. The cells form a grid with `r` rows of length `m`, on which the group acts in a simpler way: it permutes the rows,
and can induce any even permutation within them. This is the set `Ψ` of Lemma 11.9. -/

namespace AnyHardCode.Advice
open Equiv Finset PermGroups
open scoped Pointwise

variable {G Z : Type} [Group G] [MulAction G Z] {L : Subgroup G} {S : Finset Z} {r m k : ℕ}

/-- What we need to know of the cells. -/
structure IsGrid (L : Subgroup G) (S : Finset Z) (cell : Fin r → Fin m → Set Z) : Prop where
  few_rows : 2 ^ r ≤ #S
  permutes : ∀ g ∈ L, ∃ (σ : Perm (Fin r)) (τ : Fin r → Perm (Fin m)), ∀ i a, cell (σ i) (τ i a) = g • cell i a
  alternating : ∀ τ ∈ alternatingGroup (Fin m), ∃ g ∈ L, ∀ i a, cell i (τ a) = g • cell i a
  /-- A point is determined by the cells that contain it. -/
  separates : ∀ p ∈ S, ∀ q ∈ S, (∀ i a, p ∈ cell i a ↔ q ∈ cell i a) → p = q
  /-- A cell is determined by two points, one inside it and one outside. -/
  pinned : ∀ i a, ∃ p ∈ S, ∃ q ∈ S, ∀ j b, p ∈ cell j b ∧ q ∉ cell j b ↔ j = i ∧ b = a

private theorem apply_mem_smul (τ : Perm (Fin m)) (x : Set.powersetCard (Fin m) k) (a : Fin m) : τ a ∈ τ • x ↔ a ∈ x := by
  rw [← Set.powersetCard.mem_coe_iff, Set.powersetCard.coe_smul]
  exact smul_mem_smul_finset_iff τ

/-- Exchanging one element of one subset takes a tuple out of one cell only. -/
private theorem exists_exchange [Nontrivial (Set.powersetCard (Fin m) k)] (i : Fin r) (a : Fin m) :
    ∃ x y : Fin r → Set.powersetCard (Fin m) k, ∀ j b, b ∈ x j ∧ b ∉ y j ↔ j = i ∧ b = a := by
  obtain ⟨pos, lt⟩ : 0 < k ∧ k < m := by simpa using (Set.powersetCard.nontrivial_iff (α := Fin m) (n := k)).1 ‹_›
  obtain ⟨c, ne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) a
  obtain ⟨x, inside, outside⟩ := Set.powersetCard.exists_mem_notMem (n := k) pos (by simpa using lt) ne.symm
  refine ⟨fun _ => x, fun j => if j = i then swap a c • x else x, fun j b => ?_⟩
  have := apply_mem_smul (swap a c) x (swap a c b)
  grind

theorem exists_grid (product : ProductType (induced L S)) (invariant : Invariant L S) (two : 2 ≤ #S) :
    ∃ (r m : ℕ) (cell : Fin r → Fin m → Set Z), IsGrid L S cell := by
  obtain ⟨m, k, r, e, below, above⟩ := product
  have degree : #S = Fintype.card (Set.powersetCard (Fin m) k) ^ r := by simpa using Fintype.card_congr e
  have subsets : 1 < Fintype.card (Set.powersetCard (Fin m) k) := lt_of_pow_lt_pow_left' r (by rwa [one_pow, ← degree])
  have := Fintype.one_lt_card_iff_nontrivial.1 subsets
  let cell (i : Fin r) (a : Fin m) : Set Z := Subtype.val '' {p | a ∈ e p i}
  have mem (p : S) (i a) : p.1 ∈ cell i a ↔ a ∈ e p i := Subtype.val_injective.mem_set_image
  have moved {g : G} {π : Perm S} (acts : ∀ p, (π p).1 = g • p.1) {i j} {τ : Perm (Fin m)}
      (coordinate : ∀ p, e (π p) j = τ • e p i) (a) : cell j (τ a) = g • cell i a := by
    have : {p | τ a ∈ e p j} = π '' {p | a ∈ e p i} := Set.ext (π.surjective.forall.2 (by simp [coordinate, apply_mem_smul]))
    simp only [cell, this, ← Set.image_smul, Set.image_image, acts]
  refine ⟨r, m, cell, degree ▸ Nat.pow_le_pow_left subsets r, fun g hg => ?permutes, fun τ even => ?alternating,
    fun p hp q hq same => ?separates, fun i a => ?pinned⟩
  case permutes =>
    have acts := restrictTo_apply (invariant g hg)
    obtain ⟨σ, τ, coordinates⟩ := below _ ⟨g, hg, acts⟩
    exact ⟨σ, τ, fun i => moved acts (coordinates · i)⟩
  case alternating =>
    obtain ⟨π, ⟨g, hg, acts⟩, coordinates⟩ := above (fun _ => τ) fun _ => even
    exact ⟨g, hg, fun i => moved acts (coordinates · i)⟩
  case separates =>
    suffices e ⟨p, hp⟩ = e ⟨q, hq⟩ by simpa using this
    exact funext fun i => SetLike.ext fun a => by simpa only [← mem] using same i a
  case pinned =>
    obtain ⟨x, y, only⟩ := exists_exchange (k := k) i a
    exact ⟨_, (e.symm x).2, _, (e.symm y).2, by simpa only [mem, apply_symm_apply] using only⟩

namespace IsGrid
variable {cell : Fin r → Fin m → Set Z} (grid : IsGrid L S cell) {g : G} {i j : Fin r} {a b : Fin m}
include grid

theorem eq_of_cell_eq (same : cell j b = cell i a) : j = i ∧ b = a := by
  obtain ⟨p, -, q, -, only⟩ := grid.pinned i a
  exact (only j b).1 (same ▸ (only i a).2 ⟨rfl, rfl⟩)

/-- Whatever fixes two suitable points fixes a given cell. -/
theorem exists_pins (i : Fin r) (a : Fin m) : ∃ p ∈ S, ∃ q ∈ S, ∀ g ∈ L, g • p = p → g • q = q → g • cell i a = cell i a := by
  obtain ⟨p, hp, q, hq, only⟩ := grid.pinned i a
  refine ⟨p, hp, q, hq, fun g hg inside outside => ?_⟩
  obtain ⟨σ, τ, acts⟩ := grid.permutes g hg
  obtain ⟨row, column⟩ : σ i = i ∧ τ i a = a := by
    rw [← only, acts, ← inside, ← outside, Set.smul_mem_smul_set_iff, Set.smul_mem_smul_set_iff, only]
    exact ⟨rfl, rfl⟩
  rw [← acts, row, column]

/-- Whatever fixes all cells fixes all points. -/
theorem mem_fixing (invariant : Invariant L S) (hg : g ∈ L) (fixes : ∀ i a, g • cell i a = cell i a) : g ∈ fixing L S :=
  PermGroups.mem_fixing.2 ⟨hg, fun p hp => grid.separates _ (invariant g hg p hp) p hp fun i a => by
    rw [← Set.smul_mem_smul_set_iff (a := g) (x := p), fixes]⟩

/-- A row goes to a row. -/
theorem exists_row (hg : g ∈ L) (i : Fin r) : ∃ j, Set.range (cell j) = g • Set.range (cell i) := by
  obtain ⟨σ, τ, acts⟩ := grid.permutes g hg
  exact ⟨σ i, by simp only [Set.smul_set_range, ← acts]; exact ((τ i).surjective.range_comp _).symm⟩

/-- Whatever keeps a cell in its row fixes that row. -/
theorem smul_row (hg : g ∈ L) (keeps : g • cell i a = cell i b) : g • Set.range (cell i) = Set.range (cell i) := by
  obtain ⟨j, row⟩ := grid.exists_row hg i
  obtain ⟨c, same⟩ := row.ge (Set.smul_mem_smul_set ⟨a, rfl⟩)
  rw [← row, (grid.eq_of_cell_eq (same.trans keeps)).1]

end IsGrid

end AnyHardCode.Advice
