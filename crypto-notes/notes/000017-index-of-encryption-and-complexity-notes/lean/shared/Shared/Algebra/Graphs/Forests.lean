import Shared.Algebra.Graphs.Walks

/-! # Counting the edges of forests

Deleting an edge adds a component if the edge is a bridge, and otherwise changes nothing. So the numbers of edges and of
components add up to at least the number of vertices, with equality exactly for forests. -/

open Finset

namespace SimpleGraph
variable {V : Type*} {G H : SimpleGraph V} {a b u v : V}

theorem card_connectedComponent_congr (h : ∀ u v, G.Reachable u v ↔ H.Reachable u v) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
  unfold ConnectedComponent
  rw [show G.Reachable = H.Reachable from funext fun u => funext fun v => propext (h u v)]

/-- A walk avoids a given edge, or can be made to cross it once. -/
theorem Reachable.deleteEdge_cases (r : G.Reachable u v) (a b : V) :
    let R := (G.deleteEdges {s(a, b)}).Reachable
    R u v ∨ R u a ∧ R b v ∨ R u b ∧ R a v := by
  simp only [← ConnectedComponent.eq]
  set c := (G.deleteEdges {s(a, b)}).connectedComponentMk
  refine r.imp (P := fun v => c u = c v ∨ c u = c a ∧ c b = c v ∨ c u = c b ∧ c a = c v) (fun x y h => ?_) (.inl rfl)
  by_cases e : s(x, y) = s(a, b)
  · rw [Sym2.eq_iff] at e; grind
  · have : c x = c y := ConnectedComponent.eq.2 (Adj.reachable (deleteEdges_adj.2 ⟨h, e⟩))
    grind

theorem reachable_deleteEdge_iff (h : (G.deleteEdges {s(a, b)}).Reachable a b) (u v : V) :
    (G.deleteEdges {s(a, b)}).Reachable u v ↔ G.Reachable u v := by
  refine ⟨.mono (deleteEdges_le _), fun r => ?_⟩
  obtain r | ⟨p, q⟩ | ⟨p, q⟩ := r.deleteEdge_cases a b
  exacts [r, p.trans (h.trans q), p.trans (h.symm.trans q)]

/-- Deleting a bridge adds one component. -/
theorem card_connectedComponent_deleteEdge [Finite V] (e : G.Adj a b) (h : ¬(G.deleteEdges {s(a, b)}).Reachable a b) :
    Nat.card (G.deleteEdges {s(a, b)}).ConnectedComponent = Nat.card G.ConnectedComponent + 1 := by
  classical
  have := Fintype.ofFinite V
  let f : (G.deleteEdges {s(a, b)}).ConnectedComponent → G.ConnectedComponent :=
    Quot.lift G.connectedComponentMk fun _ _ r => ConnectedComponent.eq.2 (r.mono (deleteEdges_le _))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← card_univ, ← card_univ,
    ← card_erase_add_one (mem_univ (connectedComponentMk _ b))]
  congr 1
  refine card_bij (fun c _ => f c) (by simp) (fun c hc d hd hcd => ?_) fun c _ => ?_
  · obtain ⟨u, rfl⟩ := connectedComponentMk_surjective c
    obtain ⟨v, rfl⟩ := connectedComponentMk_surjective d
    have := (ConnectedComponent.eq.1 hcd).deleteEdge_cases a b
    simp only [← ConnectedComponent.eq, mem_erase] at this hc hd
    grind
  · obtain ⟨u, rfl⟩ := connectedComponentMk_surjective c
    by_cases hu : (G.deleteEdges {s(a, b)}).Reachable u b
    · exact ⟨connectedComponentMk _ a, by simpa using h,
        ConnectedComponent.eq.2 (e.reachable.trans (hu.mono (deleteEdges_le _)).symm)⟩
    · exact ⟨connectedComponentMk _ u, by simpa using hu, rfl⟩

/-- An edge lies on a cycle at most one step longer than any walk between its ends that avoids it. -/
theorem exists_isCycle_of_walk_deleteEdge (e : G.Adj a b) (p : (G.deleteEdges {s(a, b)}).Walk a b) :
    ∃ c : G.Walk b b, c.IsCycle ∧ c.length ≤ p.length + 1 := by
  obtain ⟨q, hq, hl, -⟩ := p.exists_isPath
  refine ⟨.cons e.symm (q.mapLe (deleteEdges_le _)), (Walk.cons_isCycle_iff_two_le_length _ _).2 ⟨hq.mapLe _, ?_⟩,
    by simpa using hl⟩
  rw [Walk.length_mapLe]
  have h0 : q.length ≠ 0 := fun h => e.ne (Walk.eq_of_length_eq_zero h)
  have h1 : q.length ≠ 1 := fun h => by
    have := q.adj_getVert_succ (i := 0) (by omega)
    rw [zero_add, ← h] at this
    simp at this
  omega

/-- A graph is a forest exactly when every edge is a bridge. -/
theorem isAcyclic_iff_forall_not_reachable :
    G.IsAcyclic ↔ ∀ ⦃a b⦄, G.Adj a b → ¬(G.deleteEdges {s(a, b)}).Reachable a b :=
  isAcyclic_iff_forall_adj_isBridge

variable [Fintype V] [Fintype G.edgeSet]

omit [Fintype V] in
theorem card_edgeFinset_deleteEdge [Fintype (G.deleteEdges {s(a, b)}).edgeSet] (e : G.Adj a b) :
    #(G.deleteEdges {s(a, b)}).edgeFinset + 1 = #G.edgeFinset := by
  classical
  rw [← card_erase_add_one (a := s(a, b)) (s := G.edgeFinset) (by simpa)]
  congr 2
  ext z
  induction z
  simp only [mem_edgeFinset, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff, mem_erase, and_comm]

/-- In a forest, the numbers of edges and of components add up to the number of vertices. -/
theorem IsAcyclic.card_edgeFinset_add (h : G.IsAcyclic) :
    #G.edgeFinset + Nat.card G.ConnectedComponent = Fintype.card V := by
  classical
  induction hn : #G.edgeFinset generalizing G with
  | zero =>
    have no (a b : V) : ¬G.Adj a b := by simpa using eq_empty_iff_forall_notMem.1 (card_eq_zero.1 hn) s(a, b)
    rw [zero_add, ← Nat.card_eq_fintype_card]
    exact (Nat.card_eq_of_bijective G.connectedComponentMk ⟨fun u v e =>
      (ConnectedComponent.eq.1 e).apply_eq (f := id) (by simp [no]), connectedComponentMk_surjective⟩).symm
  | succ n ih =>
    obtain ⟨z, hz⟩ := card_pos.1 (show 0 < #G.edgeFinset by omega)
    obtain ⟨a, b⟩ := z
    have e : G.Adj a b := mem_edgeFinset.1 hz
    have := card_edgeFinset_deleteEdge e
    have := card_connectedComponent_deleteEdge e (isAcyclic_iff_forall_not_reachable.1 h e)
    have := ih (h.anti (deleteEdges_le {s(a, b)})) (by omega)
    omega

theorem card_le_card_edgeFinset_add (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card V ≤ #G.edgeFinset + Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨F, hF, ha, hr⟩ := G.exists_isAcyclic_reachable_eq_le
  rw [← ha.card_edgeFinset_add, card_connectedComponent_congr (H := G) fun _ _ => by rw [hr]]
  exact Nat.add_le_add_right (card_le_card (edgeFinset_mono hF)) _

theorem isAcyclic_iff_card_le : G.IsAcyclic ↔ #G.edgeFinset + Nat.card G.ConnectedComponent ≤ Fintype.card V := by
  classical
  refine ⟨fun h => h.card_edgeFinset_add.le, fun h => isAcyclic_iff_forall_not_reachable.2 fun a b e r => ?_⟩
  have := card_edgeFinset_deleteEdge e
  have := card_connectedComponent_congr (reachable_deleteEdge_iff r)
  have := (G.deleteEdges {s(a, b)}).card_le_card_edgeFinset_add
  omega

theorem IsAcyclic.card_edgeFinset_lt [Nonempty V] (h : G.IsAcyclic) : #G.edgeFinset < Fintype.card V := by
  have : Nonempty G.ConnectedComponent := .map G.connectedComponentMk ‹_›
  have := Nat.card_pos (α := G.ConnectedComponent)
  have := h.card_edgeFinset_add
  omega

theorem Connected.card_le_card_edgeFinset_add_one (h : G.Connected) : Fintype.card V ≤ #G.edgeFinset + 1 :=
  connected_iff_card_connectedComponent.1 h ▸ G.card_le_card_edgeFinset_add

omit [Fintype G.edgeSet] in
/-- A forest has a vertex of degree at most one. -/
theorem IsAcyclic.exists_degree_le_one [Nonempty V] [DecidableRel G.Adj] (h : G.IsAcyclic) : ∃ v, G.degree v ≤ 1 := by
  by_contra! hd
  have : ∑ _v : V, 2 ≤ ∑ v, G.degree v := sum_le_sum fun v _ => hd v
  rw [sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at this
  have := h.card_edgeFinset_lt
  omega

omit [Fintype V] [Fintype G.edgeSet] in
/-- A breadth-first tree: every vertex but the root has a neighbor that is one step nearer to the root. -/
theorem Connected.exists_parent (h : G.Connected) (root : V) :
    ∃ parent : V → V, ∀ v ≠ root, G.Adj v (parent v) ∧ G.dist (parent v) root + 1 = G.dist v root := by
  refine Classical.skolem (p := fun v w => v ≠ root → G.Adj v w ∧ G.dist w root + 1 = G.dist v root) |>.1 fun v => ?_
  obtain ⟨_ | @⟨_, w, _, e, p⟩, hp⟩ := (h.1 v root).exists_walk_length_eq_dist
  · exact ⟨root, by simp⟩
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have := dist_le p
  have := dist_le (.cons e q)
  exact ⟨w, fun _ => ⟨e, by simp only [Walk.length_cons] at *; omega⟩⟩

end SimpleGraph
