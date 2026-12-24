import GraphIsomorphism.Configurations.Parts.Main

/-!
# Rectangular arrays (Proposition 10.1, Case 2)

Fix a point of an array. Its row and its column serve as axes, and every point of the array has two coordinates on them.
So the isomorphisms between two arrays that take one such point to another correspond to the bijections between the
axes.
-/

noncomputable section

namespace GraphIsomorphism

open Equiv Finset Pointwise

variable {V : Type} [DecidableEq V] {row column row' column' : V → Finset V} {o o' x y p q : V} {g t : Perm V}

/-- The points where the row and the column of `x` meet the axes through `o`. Both sets are empty outside the array of
`o`. -/
def coordinates (row column : V → Finset V) (o x : V) : Finset V × Finset V := (row x ∩ column o, row o ∩ column x)

/-- The permutations that map rows to rows and columns to columns. -/
def gridIsos (row column row' column' : V → Finset V) : Set (Perm V) :=
  {g | ∀ x, row' (g x) = g • row x ∧ column' (g x) = g • column x}

/-- The permutations that map `A` onto `A'` in this way, whatever they do elsewhere. -/
def arrayIsos (row column row' column' : V → Finset V) (A A' : Finset V) : Set (Perm V) :=
  {g | g • A = A' ∧ ∀ x ∈ A, ∀ y ∈ A, (g y ∈ row' (g x) ↔ y ∈ row x) ∧ (g y ∈ column' (g x) ↔ y ∈ column x)}

theorem eq_smul_iff {s s' : Finset V} : s' = g • s ↔ ∀ x, g x ∈ s' ↔ x ∈ s := by
  rw [Finset.ext_iff, g.surjective.forall]
  exact forall_congr' fun x => iff_congr .rfl (smul_mem_smul_finset_iff g)

theorem IsArrays.inter_eq (H : IsArrays row column) : row x ∩ column y = {p} ↔ row p = row x ∧ column p = column y := by
  have := @H.unique
  simp only [eq_singleton_iff_unique_mem, mem_inter, H.rows _ _, H.columns _ _] at this ⊢
  exact and_iff_left_of_imp fun h z hz => this (hz.1.trans h.1.symm) (hz.2.trans h.2.symm)

/-- Three corners of a rectangle determine the fourth. -/
theorem IsArrays.corner (H : IsArrays row column) (hq : row q = row o) (hp : column p = column o) :
    ∃ x, row x = row p ∧ column x = column q := by
  simpa only [H.rows _ _, H.columns _ _] using H.complete ((H.rows ..).2 hq) ((H.columns ..).2 hp)

variable [Fintype V]

/-- The array that contains `o`. -/
def arrayOf (row column : V → Finset V) (o : V) : Finset V := {x | (coordinates row column o x).1.Nonempty}

theorem mem_arrayOf_iff_of_eq (e : coordinates row' column' o' y = t • coordinates row column o x) :
    y ∈ arrayOf row' column' o' ↔ x ∈ arrayOf row column o := by
  simp only [arrayOf, mem_filter, mem_univ, e, Prod.smul_fst, ← card_pos, card_smul_finset]

namespace IsArrays

variable (H : IsArrays row column) (H' : IsArrays row' column')
include H

theorem mem_arrayOf : x ∈ arrayOf row column o ↔ ∃ p, row p = row x ∧ column p = column o := by
  simp only [arrayOf, mem_filter, mem_univ, true_and]
  simp only [coordinates, Finset.Nonempty, mem_inter, H.rows _ _, H.columns _ _]

/-- The arrays form a partition. -/
theorem arrays : IsClassMap (arrayOf row column) := by
  have le {o x} (h : x ∈ arrayOf row column o) : arrayOf row column x ⊆ arrayOf row column o := fun y hy => by
    obtain ⟨p, hp, hp'⟩ := H.mem_arrayOf.1 h
    obtain ⟨q, hq, hq'⟩ := H.mem_arrayOf.1 hy
    exact H.mem_arrayOf.2 (hq ▸ hp' ▸ H.corner hp hq')
  refine fun o x => ⟨fun h => le_antisymm (le h) (le ?_), fun h => h.le (H.mem_arrayOf.2 ⟨x, rfl, rfl⟩)⟩
  obtain ⟨p, hp, hp'⟩ := H.mem_arrayOf.1 h
  exact H.mem_arrayOf.2 (H.corner hp.symm hp'.symm)

theorem coordinates_of_notMem (h : x ∉ arrayOf row column o) : coordinates row column o x = (∅, ∅) := by
  have h' : o ∉ arrayOf row column x := fun h' => h ((H.arrays ..).2 ((H.arrays ..).1 h').symm)
  simp only [arrayOf, mem_filter, mem_univ, true_and, not_nonempty_iff_eq_empty] at h h'
  exact Prod.ext h h'

theorem coordinates_of_mem (h : x ∈ arrayOf row column o) : ∃ p q, coordinates row column o x = ({p}, {q}) :=
  let ⟨p, hp⟩ := H.mem_arrayOf.1 h
  let ⟨q, hq⟩ := H.corner hp.1.symm hp.2.symm
  ⟨p, q, Prod.ext (H.inter_eq.2 hp) (H.inter_eq.2 hq)⟩

/-- The first coordinate tells the row, and the second the column. -/
theorem mem_iff_coordinates (h : x ∈ arrayOf row column o) (y : V) :
    (y ∈ row x ↔ (coordinates row column o y).1 = (coordinates row column o x).1) ∧
      (y ∈ column x ↔ (coordinates row column o y).2 = (coordinates row column o x).2) := by
  obtain ⟨p, q, e⟩ := H.coordinates_of_mem h
  rw [e]
  simp only [coordinates, Prod.mk.injEq, H.inter_eq, H.rows _ _, H.columns _ _] at e ⊢
  grind

theorem coordinates_inj (h : x ∈ arrayOf row column o)
    (e : coordinates row column o y = coordinates row column o x) : y = x :=
  H.unique ((H.mem_iff_coordinates h y).1.2 (congrArg _ e)) ((H.mem_iff_coordinates h y).2.2 (congrArg _ e))

include H'

/-- Given a bijection between the axes, every point has a counterpart with the corresponding coordinates. -/
theorem exists_counterpart (axes : row' o' = t • row o ∧ column' o' = t • column o) (h : x ∈ arrayOf row column o) :
    ∃ y, coordinates row' column' o' y = t • coordinates row column o x := by
  obtain ⟨p, q, e⟩ := H.coordinates_of_mem h
  rw [e, Prod.smul_mk, smul_finset_singleton, smul_finset_singleton]
  simp only [coordinates, Prod.mk.injEq, H.inter_eq, H'.inter_eq] at e ⊢
  simp only [eq_smul_iff, H.rows _ _, H.columns _ _, H'.rows _ _, H'.columns _ _] at axes
  obtain ⟨y, hy, hy'⟩ := H'.corner ((axes.1 q).2 e.2.1) ((axes.2 p).2 e.1.2)
  exact ⟨y, ⟨hy.symm, (axes.2 p).2 e.1.2⟩, (axes.1 q).2 e.2.1, hy'.symm⟩

/-- Every bijection between the axes comes from a map of the arrays. -/
theorem exists_perm (axes : row' o' = t • row o ∧ column' o' = t • column o) :
    ∃ g : Perm V, ∀ x, coordinates row' column' o' (g x) = t • coordinates row column o x := by
  choose f hf using fun x : {x // x ∈ arrayOf row column o} => H.exists_counterpart H' axes x.2
  obtain ⟨g, hg⟩ := Perm.exists_extending_pair Subtype.val f Subtype.val_injective fun x y e =>
    Subtype.ext (H.coordinates_inj y.2 (MulAction.injective t (by simp only [← hf, e])))
  have inside {x} (h : x ∈ arrayOf row column o) : coordinates row' column' o' (g x) = t • coordinates row column o x :=
    (congrArg _ (hg ⟨x, h⟩)).trans (hf _)
  refine ⟨g, fun x => (em _).elim inside fun out => ?_⟩
  rw [H.coordinates_of_notMem out]
  refine H'.coordinates_of_notMem fun h => out ?_
  obtain ⟨y, e⟩ := H'.exists_counterpart H (t := t⁻¹) (o' := o) (by simp [axes]) h
  have hy := (mem_arrayOf_iff_of_eq e).2 h
  exact g.injective (H'.coordinates_inj (y := g y) h (by rw [inside hy, e, smul_inv_smul])) ▸ hy

/-- An isomorphism of two arrays maps whole rows to rows and whole columns to columns. -/
theorem smul_eq_of_mem_arrayIsos
    (hg : g ∈ arrayIsos row column row' column' (arrayOf row column o) (arrayOf row' column' o'))
    (h : x ∈ arrayOf row column o) : row' (g x) = g • row x ∧ column' (g x) = g • column x := by
  have onto := eq_smul_iff.1 hg.1.symm
  have closed {row column o x y} (H : IsArrays (V := V) row column) (h : x ∈ arrayOf row column o)
      (line : y ∈ row x ∨ y ∈ column x) : y ∈ arrayOf row column o := (H.arrays ..).1 h ▸ H.mem_arrayOf.2
    (line.elim (fun h => ⟨x, ((H.rows ..).1 h).symm, rfl⟩) fun h => ⟨y, rfl, (H.columns ..).1 h⟩)
  rw [eq_smul_iff, eq_smul_iff, ← forall_and]
  intro y
  have := hg.2 x h y
  have := closed (y := y) H h
  have := fun line => (onto y).1 (closed H' ((onto x).2 h) line)
  tauto

/-- The isomorphisms between two arrays, sorted by the image `z` of `o` and by what they do to the axes. -/
theorem mem_arrayIsos : g ∈ arrayIsos row column row' column' (arrayOf row column o) (arrayOf row' column' o') ↔
    ∃ z ∈ arrayOf row' column' o', ∃ t : Perm V, (row' z = t • row o ∧ column' z = t • column o) ∧
      ∀ x, coordinates row' column' z (g x) = t • coordinates row column o x := by
  constructor
  · intro hg
    have onto := eq_smul_iff.1 hg.1.symm
    have axes := H.smul_eq_of_mem_arrayIsos H' hg (H.arrays.self o)
    have mem := (onto o).2 (H.arrays.self o)
    refine ⟨g o, mem, g, axes, fun x => ?_⟩
    by_cases h : x ∈ arrayOf row column o
    · simp only [coordinates, axes, H.smul_eq_of_mem_arrayIsos H' hg h, Prod.smul_mk, smul_finset_inter]
    · rw [H.coordinates_of_notMem h]
      exact H'.coordinates_of_notMem (by rwa [(H'.arrays ..).1 mem, onto])
  · rintro ⟨z, hz, t, -, e⟩
    rw [← (H'.arrays ..).1 hz]
    refine ⟨(eq_smul_iff.2 fun x => mem_arrayOf_iff_of_eq (e x)).symm, fun x h y _ => ?_⟩
    simp only [H.mem_iff_coordinates h y, H'.mem_iff_coordinates ((mem_arrayOf_iff_of_eq (e x)).2 h) (g y), e,
      Prod.smul_fst, Prod.smul_snd, smul_left_cancel_iff, and_self]

/-- An isomorphism maps each array isomorphically to an array. -/
theorem mem_gridIsos : g ∈ gridIsos row column row' column' ↔
    ∀ o, ∃ o', g ∈ arrayIsos row column row' column' (arrayOf row column o) (arrayOf row' column' o') :=
  ⟨fun hg o => ⟨g o, (H.mem_arrayIsos H').2 ⟨g o, H'.arrays.self _, g, hg o, fun x => by
      simp only [coordinates, hg o, hg x, Prod.smul_mk, smul_finset_inter]⟩⟩,
    fun h x => let ⟨_, hg⟩ := h x; H.smul_eq_of_mem_arrayIsos H' hg (H.arrays.self x)⟩

end IsArrays

end GraphIsomorphism
