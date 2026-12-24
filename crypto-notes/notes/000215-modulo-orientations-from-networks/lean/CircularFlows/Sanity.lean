import CircularFlows.Planar
import CircularFlows.Sharpness

/-! # Tests of the definitions

Each notion in a hypothesis is compared with Mathlib's, or met by one example and failed by another. Nothing else depends on
this file. -/

namespace CircularFlows.Sanity
open CircularFlows Finset
open scoped Pointwise

variable {V E : Type} {G : Multigraph V E} {m : ℕ}

/-- A spanning tree is a set of edges, with no loops or parallel edges, that forms a tree in the sense of Mathlib. -/
theorem isSpanningTree_iff_isTree {T : Set E} :
    G.IsSpanningTree T ↔ (G.restrict T).IsSimple ∧ (G.restrict T).toSimpleGraph.IsTree := by
  rw [Multigraph.IsSpanningTree, Multigraph.isAcyclic_iff, SimpleGraph.isTree_iff]
  exact and_left_comm

/-- A simple graph is bridgeless if and only if none of its edges is a bridge in the sense of Mathlib. -/
theorem isBridgeless_iff [Fintype V] [Fintype E] (simple : G.IsSimple) :
    G.IsBridgeless ↔ ∀ e, ¬G.toSimpleGraph.IsBridge (G.ends e) := by
  classical
  refine ⟨fun bridgeless a bridge => ?_, fun none S one => ?_⟩
  · -- Once the bridge is deleted, it is the only edge that leaves the component of its tail.
    let H := G.toSimpleGraph.deleteEdges {G.ends a}
    refine bridgeless {v | H.Reachable (G.tail a) v} (card_eq_one.2 ⟨a, eq_singleton_iff_unique_mem.2 ⟨?_, fun e he => ?_⟩⟩)
    · have apart : ¬H.Reachable (G.tail a) (G.head a) := SimpleGraph.isBridge_iff.1 bridge
      simpa using apart
    · by_contra ne
      have adj : H.Adj (G.tail e) (G.head e) :=
        SimpleGraph.deleteEdges_adj.2 ⟨⟨⟨e, rfl⟩, simple.1 e⟩, fun same => ne (simple.2 same)⟩
      have : H.Reachable (G.tail a) (G.tail e) ↔ H.Reachable (G.tail a) (G.head e) :=
        ⟨(·.trans adj.reachable), (·.trans adj.reachable.symm)⟩
      simp [this] at he
  · obtain ⟨a, cut⟩ := card_eq_one.1 one
    have stays {u v} (r : (G.toSimpleGraph.deleteEdges {G.ends a}).Reachable u v) : (u ∈ S) = (v ∈ S) := by
      refine r.apply_eq fun x y adj => ?_
      obtain ⟨⟨⟨e, ends⟩, -⟩, survives⟩ := SimpleGraph.deleteEdges_adj.1 adj
      have : e ∉ G.cut S := fun he => survives (by rw [cut, mem_singleton] at he; rw [← ends, he]; rfl)
      rw [G.mem_cut] at this
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := G.ends_eq_iff.1 ends <;> exact propext (by tauto)
    have across := G.mem_cut.1 (cut ▸ mem_singleton_self a)
    exact none a (SimpleGraph.isBridge_iff.2 fun r => by simp [stays r] at across)

/-- The complete graph on 2m vertices has `m` edge-disjoint spanning trees, and no more. -/
theorem complete_trees (two : 2 ≤ m) :
    (completeGraph (2 * m)).HasDisjointSpanningTrees m ∧ ¬(completeGraph (2 * m)).HasDisjointSpanningTrees (m + 1) := by
  have : Nontrivial (Fin (2 * m)) := Fin.nontrivial_iff_two_le.2 (by omega)
  simp [tree_packing _ _, (complete_graphs_are_sharp m two).1]

/-- Its smallest odd cut has 2m - 1 edges. -/
theorem complete_odd_cuts (one : 1 ≤ m) :
    IsGreatest {l | (completeGraph (2 * m)).IsOddEdgeConnected l} (2 * m - 1) := by
  refine ⟨Complete.isEdgeConnected.isOddEdgeConnected, fun l large => ?_⟩
  have size : #((completeGraph (2 * m)).cut {⟨0, by omega⟩}) = 2 * m - 1 := by simp [Complete.card_cut]
  exact size ▸ large _ (by rw [size, Nat.odd_iff]; omega)

/-- Two parallel edges have no odd cut, and a cut of only two edges. -/
theorem parallel_edges (l : ℕ) : let G : Multigraph Bool Bool := ⟨fun _ => false, fun _ => true⟩
    G.IsOddEdgeConnected l ∧ ¬G.IsEdgeConnected 3 := by
  intro G
  have size : ∀ S, #(G.cut S) = 0 ∨ #(G.cut S) = 2 := by
    simp only [Multigraph.card_cut]
    decide
  exact ⟨fun S odd => by have := size S; grind, fun h => by have := h {false} false (by simp) true (by simp); grind⟩

/-- The complete graph on six vertices has a modulo 3-orientation (Figure 1), and the one on four vertices has none. -/
theorem modulo_three : (completeGraph 6).HasModuloOrientation 3 ∧ ¬(completeGraph 4).HasModuloOrientation 3 := by
  have six := (complete_graphs_are_sharp 3 (by omega)).2.1.1
  have four := (complete_graphs_are_sharp 2 le_rfl).2.1.2
  refine ⟨(orientation_iff_circular _ _ _ 1 le_rfl).2 (six.mono (by norm_num)), fun h => ?_⟩
  exact absurd (four ((orientation_iff_circular _ _ _ 1 le_rfl).1 h)) (by norm_num)

/-- Our Petersen graph is the graph of the pairs from five points, in which disjoint pairs are adjacent. -/
theorem petersen_pairs : petersenGraph.IsSimple ∧ ∃ pair : Fin 10 ≃ {s : Finset (Fin 5) // #s = 2},
    ∀ u v, petersenGraph.toSimpleGraph.Adj u v ↔ Disjoint (pair u).1 (pair v).1 := by
  let f : Fin 10 → {s : Finset (Fin 5) // #s = 2} := ![⟨{0, 1}, rfl⟩, ⟨{2, 3}, rfl⟩, ⟨{0, 4}, rfl⟩, ⟨{1, 2}, rfl⟩,
    ⟨{3, 4}, rfl⟩, ⟨{2, 4}, rfl⟩, ⟨{1, 4}, rfl⟩, ⟨{1, 3}, rfl⟩, ⟨{0, 3}, rfl⟩, ⟨{0, 2}, rfl⟩]
  refine ⟨⟨by unfold Multigraph.IsLoopless; decide +kernel, by decide +kernel⟩, .ofBijective f (by decide +kernel), ?_⟩
  simp only [Multigraph.toSimpleGraph_adj, Equiv.ofBijective_apply]
  decide +kernel

/-- Not every graph has a dual. A dual of the complete graph on six vertices would have a circular `r`-flow with r < 6, and so
six points at distances from 1 to less than 5. -/
theorem complete_not_hasDual [Fintype E] {H : Multigraph (Fin 6) E} (loopless : H.IsLoopless)
    (complete : H.toSimpleGraph = ⊤) : ¬H.HasDual := by
  rintro ⟨F, _, D, dual⟩
  obtain ⟨r, lt, -, f, flow, bounds⟩ := flows_from_odd_cuts F _ D 3 le_rfl (by decide)
    (dual.isOddEdgeConnected loopless fun _ _ cycle _ => cycle.three_le_length)
  obtain ⟨x, hx⟩ := (dual f).1 flow
  have apart {u v} (ne : u ≠ v) : 1 ≤ |x u - x v| ∧ |x u - x v| < 5 := by
    obtain ⟨e, ends⟩ := (show H.toSimpleGraph.Adj u v from complete ▸ ne).1
    have : |x u - x v| = |f e| := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H.ends_eq_iff.1 ends <;> rw [hx]
      exact abs_sub_comm ..
    norm_num at lt
    exact this ▸ ⟨(bounds e).1, by linarith [(bounds e).2]⟩
  obtain ⟨a, -, least⟩ := exists_min_image univ x univ_nonempty
  have nonneg (v) : 0 ≤ x v - x a := sub_nonneg.2 (least v (mem_univ v))
  obtain ⟨u, -, v, -, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := univ) (t := Ico (0 : ℤ) 5) (by simp)
    (f := fun v => ⌊x v - x a⌋) fun v _ => mem_coe.2 <| mem_Ico.2 ⟨Int.floor_nonneg.2 (nonneg v), Int.floor_lt.2 <| by
      obtain rfl | ne := eq_or_ne v a
      · simp
      · exact_mod_cast (abs_lt.1 (apart ne).2).2⟩
  exact (apart ne).1.not_gt (by simpa using Int.abs_sub_lt_one_of_floor_eq_floor same)

/-- Points on the moment curve. -/
def moment (N d : ℕ) (i : Fin N) (j : Fin d) : ℤ := i.val ^ j.val

/-- They meet the hypothesis of Corollary 7.2, for all `N` and `d`. -/
theorem moment_independent {N d : ℕ} (T : Finset (Fin N)) (card : #T = d) : LinearIndepOn ℝ (toReal ∘ moment N d) T := by
  let e : Fin d ≃ T := Fintype.equivOfCardEq (by simp [card])
  refine ((isBasis_iff_det_ne_zero e).2 ?_).1
  convert Matrix.det_vandermonde_ne_zero_iff.2 (show (fun j => ((e j).1.val : ℝ)).Injective from
    fun j j' same => e.injective (Subtype.ext (Fin.ext (Nat.cast_injective same)))) using 2
  ext j j'
  simp [toReal, moment]

/-- In dimension 1 the bound of Corollary 7.2 is attained: shrunk by a factor below 1 / N, the zonotope leaves gaps. -/
theorem moment_not_covers {N : ℕ} {c : ℝ} (nonneg : 0 ≤ c) (small : c * N < 1) :
    ¬CoversSpace (c • ∑ i, segment ℝ 0 (toReal (moment N 1 i))) := by
  intro covers
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨n, rfl⟩, eq⟩ := Set.eq_univ_iff_forall.1 covers fun _ => (1 + c * N) / 2
  obtain ⟨g, within, rfl⟩ := (mem_sum_segment_iff (w := fun _ => 1) (fun _ => zero_le_one)).1 (by simpa using hx)
  have value : c * ∑ i, g i + n 0 = (1 + c * N) / 2 := by simpa [toReal, moment] using congrFun eq 0
  have lower : 0 ≤ c * ∑ i, g i := mul_nonneg nonneg (sum_nonneg fun i _ => (within i).1)
  have upper : c * ∑ i, g i ≤ c * N :=
    mul_le_mul_of_nonneg_left (by simpa using sum_le_sum (s := univ) fun i _ => (within i).2) nonneg
  have pos : 0 < n 0 := by exact_mod_cast (by linarith : (0 : ℝ) < n 0)
  have : (1 : ℝ) ≤ n 0 := by exact_mod_cast pos
  linarith

end CircularFlows.Sanity
