import PolyhedronDiameter.LargestLength

/-!
# Distances in a graph give a layer system

The argument common to Lemma 9.2 and Corollary 9.3(b). Each vertex carries a complex, and the term of index `i` is the union
of the complexes at distance `i` from a fixed vertex. The sequence is convex because a walk cannot skip a layer.
-/

noncomputable section
namespace PolyhedronDiameter
open Finset SimpleGraph

variable {V X : Type*} {G : SimpleGraph X} {d n : ℕ}

/-- A graph with a complex of rank at most `d` at each vertex. For a simple polyhedron, the complex consists of the sets of
facets that meet at the vertex. -/
structure IsLabeling (G : SimpleGraph X) (d : ℕ) (label : X → Family V) : Prop where
  isComplex : ∀ v, IsComplex (label v)
  rank : ∀ v, RankAtMost (label v) d
  /-- The vertices that have a given face are connected among themselves. -/
  connected : ∀ {T u v}, T ∈ label u → T ∈ label v → ∃ p : G.Walk u v, ∀ w ∈ p.support, T ∈ label w
  /-- A maximal face determines its vertex. -/
  determines : ∀ {T u v}, Maximal (· ∈ label u) T → Maximal (· ∈ label v) T → u = v

/-- A walk has a vertex at every distance from `o` between those of its ends. -/
theorem exists_mem_support_dist_eq (o : X) {u v : X} (p : G.Walk u v) {i : ℕ} (near : G.dist o u ≤ i)
    (far : i ≤ G.dist o v) : ∃ w ∈ p.support, G.dist o w = i := by
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, le_antisymm near far⟩
  | @cons u u' v edge p ih =>
    obtain e | lt := near.eq_or_lt
    · exact ⟨u, Walk.start_mem_support _, e⟩
    have step := edge.diff_dist_adj (u := o)
    obtain ⟨w, hw, e⟩ := ih (by omega) far
    exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

variable {label : X → Family V}

theorem IsLabeling.preconnected (labeling : IsLabeling G d label) : G.Preconnected := fun u v =>
  (labeling.connected (labeling.isComplex u).empty_mem (labeling.isComplex v).empty_mem).nonempty

variable [Fintype V]

open Classical in
/-- The faces that occur at distance exactly `i` from `o`. -/
def layer (G : SimpleGraph X) (label : X → Family V) (o : X) (i : ℕ) : Finset (Finset V) :=
  {T | ∃ w, G.dist o w = i ∧ T ∈ label w}

theorem mem_layer {o : X} {i : ℕ} {T : Finset V} : T ∈ layer G label o i ↔ ∃ w, G.dist o w = i ∧ T ∈ label w := by
  simp [layer]

variable [DecidableEq V]

/-- The layers from `o` as far as `v` form a layer system. -/
theorem IsLabeling.isLayerSystem (labeling : IsLabeling G d label) (o v : X) :
    IsLayerSystem ((List.range (G.dist o v + 1)).map (layer G label o)) := by
  refine ⟨⟨fun _ term => ?_, fun _ _ _ three T hT => ?_⟩, List.pairwise_map.2 (List.pairwise_lt_range.imp ?_)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 term
    obtain ⟨w, -, e⟩ := exists_mem_support_dist_eq o (labeling.preconnected o v).some (by simp)
      (Nat.le_of_lt_succ (List.mem_range.1 hi))
    exact ⟨mem_layer.2 ⟨w, e, (labeling.isComplex w).empty_mem⟩,
      fun _ _ le hT => mem_layer.2 ((mem_layer.1 hT).imp fun w h => ⟨h.1, (labeling.isComplex w).subset_mem le h.2⟩)⟩
  · obtain ⟨i, j, k, order, rfl, rfl, rfl⟩ := three_of_map three
    have increasing : (i < j ∧ i < k) ∧ j < k := by simpa using List.pairwise_lt_range.sublist order
    obtain ⟨x, near, hx⟩ := mem_layer.1 (mem_inter.1 hT).1
    obtain ⟨y, far, hy⟩ := mem_layer.1 (mem_inter.1 hT).2
    obtain ⟨p, inside⟩ := labeling.connected hx hy
    obtain ⟨w, hw, e⟩ := exists_mem_support_dist_eq o p (i := j) (by omega) (by omega)
    exact mem_layer.2 ⟨w, e, inside w hw⟩
  · have owner {i T} (h : Maximal (· ∈ layer G label o i) T) : ∃ w, G.dist o w = i ∧ Maximal (· ∈ label w) T :=
      (mem_layer.1 h.1).imp fun w hw => ⟨hw.1, h.mono (fun _ hU => mem_layer.2 ⟨w, hw.1, hU⟩) hw.2⟩
    intro i j lt T hi hj
    obtain ⟨x, rfl, hx⟩ := owner hi
    obtain ⟨y, rfl, hy⟩ := owner hj
    exact lt.ne (by rw [labeling.determines hx hy])

theorem IsLabeling.dist_lt (labeling : IsLabeling G d label) (few : Fintype.card V ≤ n) (o v : X) : G.dist o v < F d n := by
  have := (labeling.isLayerSystem o v).length_le (d := d) (fun T hT => ?_) ((card_le_univ _).trans few)
  · rwa [List.length_map, List.length_range] at this
  obtain ⟨_, term, face⟩ := mem_unionOf.1 hT
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 term
  obtain ⟨w, -, hw⟩ := mem_layer.1 face
  exact labeling.rank w T hw

/-- A strict bound by a positive whole number passes to a supremum. -/
theorem iSup_lt_F {ι : Sort*} {f : ι → ℕ∞} (lt : ∀ i, f i < F d n) : ⨆ i, f i < F d n := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_one.2 (F_pos d n)
  simp only [e, Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top k)] at lt ⊢
  exact iSup_le lt

/-- **A labeled graph has diameter less than F(d, n).** -/
theorem IsLabeling.ediam_lt (labeling : IsLabeling G d label) (few : Fintype.card V ≤ n) : G.ediam < F d n := by
  refine iSup_lt_F fun u => iSup_lt_F fun v => ?_
  rw [← (labeling.preconnected u v).coe_dist_eq_edist]
  exact Nat.cast_lt.2 (labeling.dist_lt few u v)

end PolyhedronDiameter
