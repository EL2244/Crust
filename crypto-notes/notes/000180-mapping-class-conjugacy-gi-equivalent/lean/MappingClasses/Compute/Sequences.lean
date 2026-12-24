import MappingClasses.Compute.Cusps

/-!
# Cutting sequences

The edges that a chord crosses are numbered from `0`, starting at its initial cusp. Any one of them can be found from
its number in binary, by taking a prefix of the turns of the chord. The list of the edges of the surface under them is
the cutting sequence of Section 6.4. It is a compressed word, since an automaton prints it on reading the turns.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

variable {a b : Cusp} {i j k : ℕ} {γ : Perm Cusp} {E : Chord}

/-- The edge with the number `k` among those that the chord from `a` to `b` crosses. It has `b` on its left. -/
def crossedEdge (a b : Cusp) (k : ℕ) : Chord := walkWord (firstEdge a b) ((chordTurns a b).take k)

theorem crossedEdge_eq (ne : a ≠ b) (k : ℕ) :
    crossedEdge a b k = walkEdge (firstEdge a b) ((chordTurns a b).toList.take k) :=
  walkWord_eq (fareyTriangle_firstEdge ne).farey.symm _

theorem mem_edgesCrossed_iff_crossedEdge : E ∈ edgesCrossed a b ↔ ∃ k < weight a b, crossedEdge a b k = E := by
  by_cases h : weight a b = 0
  · simp [h, (Set.ncard_eq_zero (finite_edgesCrossed a b)).1 (weight_eq_ncard a b ▸ h)]
  obtain ⟨ne, h⟩ := not_or.1 (mt weight_eq_zero_iff.2 h)
  have := edgesCrossed_walkApex (fareyTriangle_firstEdge ne) (chordTurns a b).toList
  rw [walkApex_chordTurns ne h] at this
  simp [this, weight_eq_length_chordTurns ne h, crossedEdge_eq ne, Nat.lt_succ_iff]

theorem crossedEdge_mem (h : k < weight a b) : crossedEdge a b k ∈ edgesCrossed a b :=
  mem_edgesCrossed_iff_crossedEdge.2 ⟨k, h, rfl⟩

/-- No edge of the tessellation is crossed twice. -/
theorem eq_of_crossedEdge_eq (hi : i < weight a b) (hj : j < weight a b) (eq : crossedEdge a b i = crossedEdge a b j) :
    i = j := by
  obtain ⟨ne, long⟩ := not_or.1 (mt weight_eq_zero_iff.2 (Nat.ne_zero_of_lt hi))
  rw [crossedEdge_eq ne, crossedEdge_eq ne] at eq
  have same := congrArg List.length (walkEdge_injective (fareyTriangle_firstEdge ne).farey.symm eq)
  rw [List.length_take, List.length_take] at same
  rw [weight_eq_length_chordTurns ne long] at hi hj
  omega

theorem crossedEdge_add (ne : a ≠ b) (i j : ℕ) :
    crossedEdge a b (i + j) = walkEdge (crossedEdge a b i) (((chordTurns a b).toList.drop i).take j) := by
  rw [crossedEdge_eq ne, crossedEdge_eq ne, List.take_add, walkEdge_append]

theorem farey_crossedEdge (ne : a ≠ b) (k : ℕ) : Farey (crossedEdge a b k).1 (crossedEdge a b k).2 :=
  crossedEdge_eq ne k ▸ farey_walkEdge (fareyTriangle_firstEdge ne).farey.symm _

theorem beyond_crossedEdge (ne : a ≠ b) (le : i ≤ j) :
    Beyond (crossedEdge a b i).1 (crossedEdge a b i).2 (crossedEdge a b j).1 (crossedEdge a b j).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact crossedEdge_add ne i k ▸ beyond_walkEdge (farey_crossedEdge ne i) _

namespace Triangulation

variable (T : Triangulation)

/-- The edge of the surface that is crossed after `i`, on turning left (`true`) or right. -/
def afterTurn (i : Fin T.size) (t : Bool) : Fin T.size := T.rev (if t then T.next (T.next i) else T.next i)

theorem under_turnEdge_eq (h : Farey E.1 E.2) (t : Bool) :
    T.under (turnEdge E t).1 (turnEdge E t).2 = T.afterTurn (T.under E.1 E.2) t := by
  cases t
  · exact (T.under_rev h.triangle.rotate.farey).trans (congrArg _ (T.under_next h.triangle))
  · exact (T.under_rev h.triangle.rotate.rotate.farey).trans
      (congrArg _ ((T.under_next h.triangle.rotate).trans (congrArg _ (T.under_next h.triangle))))

/-- The numbers of the oriented edges of the surface that the arc from `a` to `b` crosses, in order. -/
@[irreducible] def cuttingSequence (a b : Cusp) : Word ℕ :=
  ⟨(List.range (weight a b)).map fun k => (T.under (crossedEdge a b k).1 (crossedEdge a b k).2).val⟩

theorem toList_cuttingSequence (a b : Cusp) : (T.cuttingSequence a b).toList =
    (List.range (weight a b)).map fun k => (T.under (crossedEdge a b k).1 (crossedEdge a b k).2).val := by
  rw [cuttingSequence]

private theorem map_under_walkEdge (h : Farey E.1 E.2) (w : List Bool) :
    ((List.range (w.length + 1)).map fun k => (T.under (walkEdge E (w.take k)).1 (walkEdge E (w.take k)).2).val) =
      (T.under E.1 E.2).val :: transduce T.afterTurn (fun i t => [(T.afterTurn i t).val]) (T.under E.1 E.2) w := by
  induction w generalizing E with
  | nil => rfl
  | cons t w ih =>
    rw [transduce, ← T.under_turnEdge_eq h, List.singleton_append, ← ih (farey_turnEdge h t), List.range_succ_eq_map]
    simp [Function.comp_def]

end Triangulation

/-- The cutting sequence of any arc, simple or not, can be computed. -/
@[ptime] theorem ptime_cuttingSequence {A : Type} {e : A → Tree} {T : A → Triangulation} {x y : A → Cusp}
    (hT : PTime e T) (hx : PTime e x) (hy : PTime e y) : PTime e fun a => (T a).cuttingSequence (x a) (y a) := by
  obtain ⟨i, hi, eq⟩ : ∃ i : ∀ a, Fin (T a).size, PTime e i ∧
      ∀ a, i a = (T a).under (firstEdge (x a) (y a)).1 (firstEdge (x a) (y a)).2 := ⟨_, by polytime, fun _ => rfl⟩
  refine .congr (f := fun a => if weight (x a) (y a) = 0 then default else ⟨[(i a).val]⟩ ++
    (chordTurns (x a) (y a)).transduce (T a).afterTurn (fun i t => ⟨[((T a).afterTurn i t).val]⟩) (i a))
    (by polytime) fun a => Word.ext ?_
  rw [Triangulation.toList_cuttingSequence]
  split
  next h => simp [h]
  next h =>
    obtain ⟨ne, h⟩ := not_or.1 (mt weight_eq_zero_iff.2 h)
    simp only [weight_eq_length_chordTurns ne h, crossedEdge_eq ne, eq]
    exact (T a).map_under_walkEdge (fareyTriangle_firstEdge ne).farey.symm _

end MappingClasses
