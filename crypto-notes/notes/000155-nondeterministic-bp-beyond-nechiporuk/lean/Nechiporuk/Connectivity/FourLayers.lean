import Nechiporuk.Connectivity.CycleCovers

/-!
# Four layers between a source and a sink (Step 6 of Section 8.2)

In a layered graph all paths have the same length, so their terms in the determinant have the same sign. The closed-up
graph is therefore singular over a field exactly if the number of paths is zero in that field.
-/

noncomputable section

namespace Nechiporuk.Connectivity

open Finset

variable {L : Type} [Field L]

section Layered

variable {V : Type} [Fintype V] {s t : V} {x : V × V → Bool} {count : V → ℕ}

/-- `count u` satisfies the recurrence for the number of paths from `u` to `t`. -/
structure CountsPaths (t : V) (x : V × V → Bool) (count : V → ℕ) : Prop where
  sink : count t = 1
  step : ∀ u ≠ t, count u = ∑ w, if x (u, w) then count w else 0

theorem CountsPaths.pos (h : CountsPaths t x count) (path : Reaches s t x) : 0 < count s := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => simp [h.sink]
  | @head u w arc _ ih =>
    obtain rfl | hu := eq_or_ne u t
    · simp [h.sink]
    · rw [h.step u hu]
      exact ih.trans_le ((ite_eq_left arc).ge.trans
        (single_le_sum (f := fun w => if x (u, w) then count w else 0) (fun _ _ => Nat.zero_le _) (mem_univ w)))

theorem CountsPaths.nonsingular_iff [DecidableEq V] (h : CountsPaths t x count) (depth : V → ℕ) (bottom : depth t = 0)
    (layered : ∀ u w, x (u, w) → depth u = depth w + 1) : Nonsingular L s t x ↔ (count s : L) ≠ 0 := by
  -- Up to a factor, the only candidate for a vector in the kernel is the signed number of paths.
  let signed (u : V) : L := (-1) ^ depth u * count u
  have successors {z : V → L} (c : L) {u : V} (hu : u ≠ t) (hz : ∀ w, x (u, w) → z w = c * signed w) :
      ∑ w, (if u ≠ w ∧ x (u, w) then z w else 0) = -(c * signed u) := by
    simp only [signed, h.step u hu, Nat.cast_sum, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases arc : x (u, w)
    · have ne : u ≠ w := by rintro rfl; simpa using layered u u arc
      simp [arc, ne, hz w arc, signed, layered u w arc, pow_succ]
    · simp [arc]
  refine ⟨fun nonsingular zero => ?_, fun ne z hz => ?_⟩
  · have := nonsingular signed ⟨by simp [signed, zero], fun u hu => by rw [successors 1 hu (by simp)]; ring⟩ t
    simp [signed, bottom, h.sink] at this
  · have multiple (u : V) : z u = z t * signed u := by
      induction hn : depth u using Nat.strong_induction_on generalizing u with
      | _ n ih =>
        obtain rfl | hu := eq_or_ne u t
        · simp [signed, bottom, h.sink]
        · have row := hz.row u hu
          rw [successors (z t) hu fun w arc => ih _ (by have := layered u w arc; omega) w rfl] at row
          linear_combination row
    have last : z t = 0 := by simpa [signed, ne] using (multiple s).symm.trans hz.source
    exact fun u => by rw [multiple, last, zero_mul]

end Layered

namespace FourLayers

variable {k : ℕ} (x : Fin 3 × Fin k × Fin k → Bool)

/-- The source, the sink and four layers of `k` vertices. -/
abbrev Vertex (k : ℕ) := Bool ⊕ Fin 4 × Fin k

@[match_pattern] abbrev source : Vertex k := .inl false

@[match_pattern] abbrev sink : Vertex k := .inl true

theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = 2 + 4 * k := by simp

/-- The layers, with all arcs from the source to the first and from the last to the sink. -/
def graph : Vertex k × Vertex k → Bool
  | (source, .inr (l, _)) => l = 0
  | (.inr (l, i), .inr (l', j)) => if l'.val = l + 1 then x (.ofNat 3 l, i, j) else false
  | (.inr (l, _), sink) => l = 3
  | _ => false

theorem isSubstitution_graph : IsSubstitution (graph (k := k)) := by
  rintro ⟨(_ | _) | ⟨l, i⟩, (_ | _) | ⟨l', j⟩⟩ <;> try exact .inl ⟨_, fun _ => rfl⟩
  by_cases h : l'.val = l + 1
  exacts [.inr ⟨_, fun _ => ite_eq_left h⟩, .inl ⟨_, fun _ => ite_eq_right h⟩]

/-- The number of paths from a vertex to the sink. -/
def count : Vertex k → ℕ :=
  let before (l : Fin 3) (paths : Fin k → ℕ) (i : Fin k) : ℕ := ∑ j, if x (l, i, j) then paths j else 0
  fun
  | source => layeredPaths x
  | .inr (0, i) => before 0 (before 1 (before 2 1)) i
  | .inr (1, i) => before 1 (before 2 1) i
  | .inr (2, i) => before 2 1 i
  | .inr (3, _) | sink => 1

theorem countsPaths : CountsPaths sink (graph x) (count x) := by
  refine ⟨rfl, ?_⟩
  rintro ((_ | _) | ⟨l, i⟩) hu
  · have row_sums (A : Matrix (Fin k) (Fin k) ℕ) (i : Fin k) : ∑ j, A i j = A.mulVec 1 i := by
      simp [Matrix.mulVec, dotProduct]
    rw [show count x (.inl false) = layeredPaths x from rfl, layeredPaths]
    simp only [row_sums (_ * _), ← Matrix.mulVec_mulVec]
    simp [Fintype.sum_prod_type, Fin.sum_univ_four, graph, count, Matrix.mulVec, dotProduct, bitMatrix]
  · exact (hu rfl).elim
  · fin_cases l <;> simp [Fintype.sum_prod_type, Fin.sum_univ_four, graph, count, -Fin.ofNat_eq_cast]

theorem nonsingular_iff : Nonsingular L source sink (graph x) ↔ (layeredPaths x : L) ≠ 0 := by
  refine (countsPaths x).nonsingular_iff (fun | source => 5 | .inr (l, _) => 4 - l | sink => 0) rfl ?_
  rintro ((_ | _) | ⟨l, i⟩) ((_ | _) | ⟨l', j⟩) <;> simp [graph] <;> omega

end FourLayers

open FourLayers

variable {V : Type} [Fintype V] [DecidableEq V] {s t : V} {k : ℕ}

/-- Every function that detects paths over ℚ has BMM as a subfunction. -/
theorem DetectsPaths.somePath {g : BooleanFunction (V × V)} (h : DetectsPaths ℚ s t g) (ne : s ≠ t)
    (room : 2 + 4 * k ≤ Fintype.card V) : IsSubfunction (somePath k) g := by
  obtain ⟨e, rfl, rfl⟩ := exists_embedding (s' := source) (t' := sink) (by simp) ne ((card_vertex k).trans_le room)
  exact ⟨_, (isSubstitution_pad e).comp isSubstitution_graph, fun x =>
    ⟨fun pos => (h.pad e).of_nonsingular _ ((FourLayers.nonsingular_iff x).2 (Nat.cast_ne_zero.2 (Nat.ne_of_gt pos))),
      fun accepted => (countsPaths x).pos ((h.pad e).reaches _ accepted)⟩⟩

/-- Nonsingularity over F₂ has ⊕IMM as a subfunction. -/
theorem oddPaths_isSubfunction (ne : s ≠ t) (room : 2 + 4 * k ≤ Fintype.card V) :
    IsSubfunction (oddPaths k) (Nonsingular (ZMod 2) s t) := by
  obtain ⟨e, rfl, rfl⟩ := exists_embedding (s' := source) (t' := sink) (by simp) ne ((card_vertex k).trans_le room)
  refine ⟨_, (isSubstitution_pad e).comp isSubstitution_graph, fun x => ?_⟩
  rw [nonsingular_pad, FourLayers.nonsingular_iff, oddPaths, ZMod.natCast_ne_zero_iff_odd]

end Nechiporuk.Connectivity
