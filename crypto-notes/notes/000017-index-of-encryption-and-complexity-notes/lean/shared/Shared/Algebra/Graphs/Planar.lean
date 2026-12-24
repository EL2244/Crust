import Shared.Algebra.Graphs.PlanarDefs
import Shared.Algebra.Graphs.Planar.Mader
import Shared.Algebra.Graphs.Planar.VanKampen

/-! # A planar graph has at most `3 n - 6` edges

The usual proof, by Euler's formula, needs the Jordan curve theorem. This one does not. More edges would give a `K₅` minor by
Mader's theorem, and its drawing would contradict van Kampen's theorem. -/

open Finset

open VanKampen

namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

namespace PlaneDrawing
variable (D : G.PlaneDrawing) {S T : Set V} {u v : V}

/-- The part of the plane that is covered by the vertices `S` and the edges between them. -/
def picture (S : Set V) : Set (ℝ × ℝ) :=
  {x | (∃ v ∈ S, D.point v = x) ∨ ∃ e : G.edgeSet, (∀ v ∈ e.1, v ∈ S) ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, D.arc e t = x}

theorem point_mem_picture (h : v ∈ S) : D.point v ∈ D.picture S := .inl ⟨v, h, rfl⟩

theorem picture_mono (h : S ⊆ T) : D.picture S ⊆ D.picture T := by
  rintro x (⟨v, hv, e⟩ | ⟨e, he, ht⟩)
  exacts [.inl ⟨v, h hv, e⟩, .inr ⟨e, fun v hv => h (he v hv), ht⟩]

/-- Disjoint sets of vertices have disjoint pictures. -/
theorem disjoint_picture (h : Disjoint S T) : Disjoint (D.picture S) (D.picture T) := by
  rw [Set.disjoint_left] at h ⊢
  rintro x (⟨u, hu, rfl⟩ | ⟨e, he, s, hs, rfl⟩) (⟨v, hv, eq⟩ | ⟨f, hf, t, ht, eq⟩)
  · exact h hu (D.point_injective eq ▸ hv)
  · exact D.arc_ne_point f t ht u eq
  · exact D.arc_ne_point e s hs v eq.symm
  · obtain ⟨rfl, -⟩ := D.no_crossing f e t ht s hs eq
    exact h (he _ f.1.out_fst_mem) (hf _ f.1.out_fst_mem)

theorem joinedIn_of_adj (h : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S) : JoinedIn (D.picture S) (D.point u) (D.point v) := by
  let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.2 h⟩
  have along {u v} (hu : u ∈ S) (hv : v ∈ S) (start : D.arc e 0 = D.point u) (stop : D.arc e 1 = D.point v) :
      JoinedIn (D.picture S) (D.point u) (D.point v) := by
    refine .ofLine (D.arc_continuous e) start stop ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain rfl | pos := ht.1.eq_or_lt
    · exact start ▸ D.point_mem_picture hu
    obtain rfl | lt := ht.2.eq_or_lt
    · exact stop ▸ D.point_mem_picture hv
    exact .inr ⟨e, fun w hw => by obtain rfl | rfl := Sym2.mem_iff.1 hw <;> assumption, t, ⟨pos, lt⟩, rfl⟩
  obtain ends | ends := Sym2.eq_iff.1 (D.arc_ends e)
  exacts [along hu hv ends.1 ends.2, (along hv hu ends.1 ends.2).symm]

/-- A connected set of vertices has a connected picture. -/
theorem joinedIn_of_contractible (h : G.Contractible S) (hu : u ∈ S) (hv : v ∈ S) :
    JoinedIn (D.picture S) (D.point u) (D.point v) := by
  induction h generalizing u v with
  | singleton w => cases hu; cases hv; exact .refl (D.point_mem_picture rfl)
  | @union S T _ _ touches inS inT =>
    obtain ⟨x, hx, y, hy, adj⟩ := touches
    have to_y : ∀ u ∈ S ∪ T, JoinedIn (D.picture (S ∪ T)) (D.point u) (D.point y) := by
      rintro u (hu | hu)
      · exact ((inS hu hx).mono (D.picture_mono Set.subset_union_left)).trans (D.joinedIn_of_adj adj (.inl hx) (.inr hy))
      · exact (inT hu hy).mono (D.picture_mono Set.subset_union_right)
    exact (to_y u hu).trans (to_y v hv).symm

end PlaneDrawing

/-- A planar graph has no `K₅` minor. -/
theorem IsPlanar.not_hasCliqueMinorIn_five (h : G.IsPlanar) (U : Finset V) : ¬G.HasCliqueMinorIn U 5 := by
  obtain ⟨D⟩ := h
  rintro ⟨B, connected, -, hB⟩
  -- Choose a vertex in each of the five sets, and join every two of them within the picture of their two sets.
  choose v hv using fun i => (connected i).nonempty
  have joined (i j) : JoinedIn (D.picture (B i ∪ B j)) (D.point (v i)) (D.point (v j)) := by
    obtain rfl | ne := eq_or_ne i j
    · exact .refl (D.point_mem_picture (.inl (hv i)))
    · exact D.joinedIn_of_contractible ((connected i).union (connected j) (hB i j ne).2) (.inl (hv i)) (.inr (hv j))
  have mem (i j t) : (joined i j).somePath.extend t ∈ D.picture (B i ∪ B j) := (joined i j).somePath_mem _
  have unique {i j x} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by_contra fun ne => Set.disjoint_left.1 (hB i j ne).1 hi hj
  obtain ⟨i, j, k, l, nodup, s, t, meet⟩ := exists_crossing (p := fun i => D.point (v i))
    (fun i j e => unique (hv i) (D.point_injective e ▸ hv j)) (fun i j => (joined i j).somePath.extend)
    (fun _ _ => Path.continuous_extend _) (fun _ _ => Path.extend_zero _) fun _ _ => Path.extend_one _
  have apart : Disjoint (B i ∪ B j) (B k ∪ B l) := Set.disjoint_left.2 <| by
    rintro x (h | h) (h' | h') <;> simp [unique h h'] at nodup
  exact Set.disjoint_left.1 (D.disjoint_picture apart) (mem i j s) (meet ▸ mem k l t)

variable [Fintype V] [DecidableRel G.Adj]

/-- Any `n ≥ 3` vertices of a planar graph span at most `3 n - 6` edges. (`interedges` counts each of them twice.) -/
theorem IsPlanar.card_interedges_add_le (h : G.IsPlanar) {U : Finset V} (hU : 3 ≤ #U) :
    #(G.interedges U U) + 12 ≤ 6 * #U :=
  not_lt.1 fun many => h.not_hasCliqueMinorIn_five U (hasCliqueMinorIn_of_many_edges le_rfl G U hU many)

/-- Every part of a planar graph has average degree at most 6. -/
theorem IsPlanar.card_interedges_le (h : G.IsPlanar) (U : Finset V) : #(G.interedges U U) ≤ 6 * #U := by
  obtain hU | hU := le_total 3 #U
  · exact (Nat.le_add_right _ _).trans (h.card_interedges_add_le hU)
  · exact (G.card_interedges_le_mul U U).trans (Nat.mul_le_mul_right _ (by omega))

/-- **A planar graph with `n ≥ 3` vertices has at most `3 n - 6` edges.** -/
theorem IsPlanar.card_edgeFinset_le (h : G.IsPlanar) (hV : 3 ≤ Fintype.card V) :
    #G.edgeFinset ≤ 3 * Fintype.card V - 6 := by
  classical
  have := h.card_interedges_add_le (U := univ) hV
  simp only [card_interedges, ← card_filter, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree,
    sum_degrees_eq_twice_card_edges, card_univ] at this
  omega

/-- The complete graph on five vertices is not planar. -/
theorem not_isPlanar_top_fin_five : ¬(⊤ : SimpleGraph (Fin 5)).IsPlanar := fun h => by
  have := h.card_edgeFinset_le (by decide)
  rw [card_edgeFinset_top_eq_card_choose_two] at this
  revert this; decide

end SimpleGraph
