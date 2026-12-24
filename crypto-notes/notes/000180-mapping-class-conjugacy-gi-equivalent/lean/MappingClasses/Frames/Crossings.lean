import MappingClasses.Frames.Retriangulate
import MappingClasses.Frames.Order
import MappingClasses.Arcs.Crossings
import MappingClasses.Compute.Sequences
import MappingClasses.Cover.Lifts

/-!
# Computing the crossings of arcs

In a triangulation that contains an arc system, the crossings of a chord with the system are some of the letters of its
cutting sequence. So they can be counted, and each can be found from its number by binary search.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Triangulation

variable {T T' : Triangulation} {φ : Perm Cusp} {A : List Chord} {x y : Cusp}

/-- The numbers of the oriented edges to which `φ` takes the arcs in `A`. -/
def edgeNumbers (T' : Triangulation) (φ : Perm Cusp) (A : List Chord) : List ℕ :=
  A.flatMap fun a => [(T'.under (φ a.1) (φ a.2)).val, (T'.under (φ a.2) (φ a.1)).val]

theorem under_mem_edgeNumbers (hφ : IsLift T T' φ) (edges : ∀ a ∈ A, Farey (φ a.1) (φ a.2)) {w : Chord} :
    Farey (φ w.1) (φ w.2) ∧ (T'.under (φ w.1) (φ w.2)).val ∈ T'.edgeNumbers φ A ↔ w ∈ T.arcs {a | a ∈ A} := by
  have same {a : Chord} (edge : Farey (φ a.1) (φ a.2)) :
      T.SameArc a w ↔ Farey (φ w.1) (φ w.2) ∧ (T'.under (φ w.1) (φ w.2)).val = T'.under (φ a.1) (φ a.2) := by
    rw [Fin.val_inj, ← over_iff, ← sameArc_smul_iff hφ]
    exact ⟨fun ⟨γ, hγ, (hx : _ = φ w.1), (hy : _ = φ w.2)⟩ => hx ▸ hy ▸ (T'.over_under edge).map hγ,
      (T'.over_under edge).exists_deck⟩
  simp only [edgeNumbers, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, ← exists_and_left]
  refine exists_congr fun a => and_left_comm.trans (and_congr_right fun ha => ?_)
  rw [same (edges a ha), same (a := a.swap) (edges a ha).symm]
  exact and_or_left

private theorem nearer_crossedEdge {i j : ℕ} (lt : i < j) (hj : j < weight x y) :
    NearerStrand x (crossedEdge x y i).swap (crossedEdge x y j).swap := by
  obtain ⟨ne, -⟩ := not_or.1 (mt weight_eq_zero_iff.2 (Nat.ne_zero_of_lt hj))
  have distinct : crossedEdge x y i ≠ crossedEdge x y j := mt (eq_of_crossedEdge_eq (lt.trans hj) hj) lt.ne
  dsimp only [Prod.swap]
  by_picture [(crossedEdge_mem (lt.trans hj)).2, (crossedEdge_mem hj).2, beyond_crossedEdge ne lt.le,
    mt Prod.ext_iff.2 distinct]

/-- The crossings with a system of edges, read off the cutting sequence. -/
theorem IsArcSystem.crossed_eq_map (h : T.IsArcSystem {a | a ∈ A}) (hφ : IsLift T T' φ)
    (edges : ∀ a ∈ A, Farey (φ a.1) (φ a.2)) (x y : Cusp) :
    T.crossed {a | a ∈ A} x y = ((List.range (weight (φ x) (φ y))).filter fun k =>
      (T'.under (crossedEdge (φ x) (φ y) k).1 (crossedEdge (φ x) (φ y) k).2).val ∈ T'.edgeNumbers φ A).map
        fun k => φ⁻¹ • (crossedEdge (φ x) (φ y) k).swap := by
  refine h.crossed_eq (fun w => ?_) (List.pairwise_map.2 (.filter _ (List.pairwise_lt_range.imp_of_mem ?_)))
  · have across : Farey (φ w.2) (φ w.1) ∧ Ccw x w.1 y ∧ Ccw y w.2 x ↔ (φ w.2, φ w.1) ∈ edgesCrossed (φ x) (φ y) :=
      and_congr_right fun _ => by
        simp only [hφ.ccw_iff]
        by_picture []
    have swap : w ∈ T.arcs {a | a ∈ A} ↔ (w.2, w.1) ∈ T.arcs {a | a ∈ A} := ⟨swap_mem_arcs, swap_mem_arcs⟩
    rw [mem_strands_iff_mem_arcs, swap, ← under_mem_edgeNumbers hφ edges, and_right_comm, across,
      mem_edgesCrossed_iff_crossedEdge]
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, inv_smul_eq_iff,
      Prod.swap_eq_iff_eq_swap]
    exact ⟨fun ⟨k, ⟨lt, marked⟩, eq⟩ => ⟨⟨k, lt, eq⟩, by rwa [eq] at marked⟩,
      fun ⟨⟨k, lt, eq⟩, marked⟩ => ⟨k, ⟨lt, by rwa [eq]⟩, eq⟩⟩
  · intro i j _ hj lt
    simpa [NearerStrand, smul_chord] using Or.imp hφ.inv.ccw hφ.inv.ccw (nearer_crossedEdge lt (List.mem_range.1 hj))

end Triangulation

/-- One can count the crossings of any chord with an arc system. -/
theorem canFind_length_crossed :
    CanFind (fun ((T, A, _) : Triangulation × List Chord × Chord) => T.IsArcSystem {a | a ∈ A})
      fun (T, A, c) (n : Binary ℕ) => n.val = (T.crossed {a | a ∈ A} c.1 c.2).length := by
  refine ⟨fun (T, A, c) =>
    let (T', φ) := canFind_frame.run (T, A)
    ⟨(T'.cuttingSequence (φ.1 c.1) (φ.1 c.2)).countP (· ∈ T'.edgeNumbers φ.1 A)⟩, by polytime, fun (T, A, c) h => ?_⟩
  obtain ⟨hφ, edges⟩ := canFind_frame.spec (T, A) h
  simp only [h.crossed_eq_map hφ edges, Word.countP, Triangulation.toList_cuttingSequence, List.countP_map,
    List.length_map, ← List.countP_eq_length_filter, Function.comp_def]

/-- Binary search on the number of marked letters in a prefix finds the `k`-th marked letter. -/
private theorem getElem_filter_range {p : ℕ → Bool} {n k : ℕ} (lt : k < ((List.range n).filter p).length) :
    ((List.range n).filter p)[k] = bisect (fun j => ((List.range n).take j).countP p ≤ k) n := by
  obtain ⟨hj, before, after⟩ := bisect_spec (p := fun j => ((List.range n).take j).countP p ≤ k) (N := n) (by simp)
    (by simpa [List.countP_eq_length_filter] using lt)
  generalize bisect _ n = j at *
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [List.take_range, Nat.min_eq_left (by omega), List.countP_eq_length_filter] at before after
  have marked : p j := by
    by_contra h
    simp [List.range_succ, h, before] at after
  obtain rfl : k = ((List.range j).filter p).length := by
    simp [List.range_succ, marked] at after
    omega
  simp [List.range_add, List.range_succ, marked]

/-- One can find the `k`-th crossing of any chord with an arc system. -/
theorem canFind_get_crossed :
    CanFind (fun ((T, A, _, _) : Triangulation × List Chord × Chord × Binary ℕ) => T.IsArcSystem {a | a ∈ A})
      fun (T, A, c, k) (w : Chord) => ∀ h, w = (T.crossed {a | a ∈ A} c.1 c.2)[k.val]'h := by
  refine ⟨fun (T, A, c, k) =>
    let (T', φ) := canFind_frame.run (T, A)
    let E := crossedEdge (φ.1 c.1) (φ.1 c.2) <| bisect
      (fun j => ((T'.cuttingSequence (φ.1 c.1) (φ.1 c.2)).take j).countP (· ∈ T'.edgeNumbers φ.1 A) ≤ k.val)
      (weight (φ.1 c.1) (φ.1 c.2))
    (φ.1⁻¹ E.2, φ.1⁻¹ E.1), by polytime, fun (T, A, c, k) h lt => ?_⟩
  obtain ⟨hφ, edges⟩ := canFind_frame.spec (T, A) h
  simp only [h.crossed_eq_map hφ edges, List.getElem_map, getElem_filter_range, Word.countP, Word.toList_take,
    Triangulation.toList_cuttingSequence, ← List.map_take, List.countP_map, Function.comp_def, smul_chord, Prod.swap]

/-- One can find the first crossing of any chord with an arc system, if there is one. -/
theorem canFind_firstCrossed :
    CanFind (fun ((T, A, c) : Triangulation × List Chord × Chord) =>
        T.IsArcSystem {a | a ∈ A} ∧ ¬ Misses (T.arcs {a | a ∈ A}) c.1 c.2)
      fun (T, A, c) (w : Chord) => IsFirstCrossed (T.arcs {a | a ∈ A}) c.1 c.2 w.1 w.2 := by
  refine ⟨fun (T, A, c) => canFind_get_crossed.run (T, A, c, ⟨0⟩), by polytime, fun (T, A, c) ⟨h, crosses⟩ => ?_⟩
  obtain ⟨p, q, first⟩ := h.lifted.exists_isFirstCrossed crosses
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.1 (h.head_crossed first)
  simpa only [(canFind_get_crossed.spec (T, A, c, ⟨0⟩) h lt).trans eq] using first

/-- One can count the crossings of any chord `c` with a simple arc `a`. -/
theorem canFind_arcInter : CanFind (fun ((T, _, a) : Triangulation × Chord × Chord) => T.IsArc a)
    fun (T, c, a) (n : Binary ℕ) => n.val = T.arcInter c a := by
  refine ⟨fun (T, c, a) =>
    let (T', φ) := canFind_frame.run (T, [a])
    ⟨T'.crossings (φ.1 c.1) (φ.1 c.2) (T'.under (φ.1 a.1) (φ.1 a.2))⟩, by polytime, fun (T, c, a) h => ?_⟩
  obtain ⟨hφ, edges⟩ := canFind_frame.spec (T, [a]) (h.isArcSystem.mono fun _ => List.mem_singleton.1)
  exact (Triangulation.crossings_eq_arcInter (Triangulation.over_under _ (edges a List.mem_cons_self)) _ _).trans
    (Triangulation.arcInter_smul (a := c) (b := a) hφ)

/-- One can decide whether a chord `c` crosses a simple arc `a`. -/
theorem canFind_apart : CanFind (fun ((T, _, a) : Triangulation × Chord × Chord) => T.IsArc a)
    fun (T, c, a) (b : Bool) => b ↔ T.Apart c a :=
  ⟨fun p => (canFind_arcInter.run p).val = 0, by polytime, fun (T, c, a) h =>
    decide_eq_true_iff.trans (canFind_arcInter.spec (T, c, a) h ▸ T.arcInter_eq_zero)⟩

variable {α : Type} {e : α → Tree} {T : α → Triangulation}

/-- To test whether chords form an arc system, try to make them edges. -/
@[ptime] theorem pdec_isArcSystem {A : α → List Chord} (hT : PTime e T) (hA : PTime e A) :
    PDec e fun i => (T i).IsArcSystem {a | a ∈ A i} := by
  obtain ⟨F, fast, spec⟩ := canFind_frame
  have test : PDec e fun i => IsLift (T i) (F (T i, A i)).1 (F (T i, A i)).2.1 ∧
      ∀ a ∈ A i, Farey ((F (T i, A i)).2.1 a.1) ((F (T i, A i)).2.1 a.2) := by polytime
  exact test.congr fun i => ⟨spec (T i, A i), fun ⟨hφ, edges⟩ => ⟨fun a ha => mt (congrArg _) (edges a ha).ne,
    fun a ha b hb => (Triangulation.apart_smul_iff hφ).1 (Triangulation.apart_of_farey (edges a ha) (edges b hb))⟩⟩

/-- One can decide whether an arc is simple. -/
@[ptime] theorem pdec_isArc {a : α → Chord} (hT : PTime e T) (ha : PTime e a) : PDec e fun i => (T i).IsArc (a i) :=
  (pdec_isArcSystem (A := fun i => [a i]) hT (by polytime)).congr fun _ =>
    ⟨fun h => h.isArcSystem.mono fun _ => List.mem_singleton.1, fun h => h.isArc List.mem_cons_self⟩

end MappingClasses
