import List123.EdgeForms
import List123.Splitting
import Shared.Algebra.Graphs.Walks
import Shared.LinearAlgebra.Determinant

/-!
# Lists of two, outside a forest (Section 6.5)

Here no row is repeated, and the determinant takes what rows it likes. Those rows are linearly independent, so their edges
contain no cycle. Together with the bridges they make up the forest.
-/

open Finset SimpleGraph

namespace List123

variable {K V ι σ : Type*} {G : SimpleGraph V}

/-! ## Edges on cycles -/

/-- The edges of `G` that lie on some cycle, which are all but the bridges. -/
def onCycles (G : SimpleGraph V) : SimpleGraph V := G.deleteEdges {e | G.IsBridge e}

theorem onCycles_le : onCycles G ≤ G := deleteEdges_le _

/-- An edge on a cycle is continued by another edge. -/
theorem exists_adj_of_onCycles {u v : V} (h : (onCycles G).Adj u v) : ∃ w ≠ v, G.Adj u w := by
  have round : (G.deleteEdges {s(u, v)}).Reachable u v := not_not.1 (deleteEdges_adj.1 h).2
  obtain ⟨x, rfl, w, -, hw⟩ := round.exists_boundary_edge (S := {u}) rfl h.ne'
  rw [deleteEdges_adj] at hw
  exact ⟨w, fun e => hw.2 (e ▸ rfl), hw.1⟩

/-- So the form of an edge on a cycle has at least two variables. -/
theorem two_le_card_adjacentEdges [Fintype V] {e : Sym2 V} (he : e ∈ (onCycles G).edgeSet) : 2 ≤ #(adjacentEdges G e) := by
  cases e with | h u v
  rw [mem_edgeSet] at he
  obtain ⟨u', hu, hu'⟩ := exists_adj_of_onCycles he
  obtain ⟨v', hv, hv'⟩ := exists_adj_of_onCycles he.symm
  refine one_lt_card.2 ⟨s(u, u'), ?_, s(v, v'), ?_, ?_⟩ <;> simp [mem_adjacentEdges, he.ne, he.ne', *]

/-- A subgraph is a forest if it is one without the bridges, since no cycle uses them. -/
theorem isAcyclic_of_inf_onCycles {G₀ : SimpleGraph V} (hG₀ : G₀ ≤ G) (h : (G₀ ⊓ onCycles G).IsAcyclic) : G₀.IsAcyclic := by
  refine fun v c hc => h _ (hc.transfer fun e he => ?_)
  rw [edgeSet_inf, onCycles, edgeSet_deleteEdges]
  exact ⟨c.edges_subset_edgeSet he, edgeSet_mono hG₀ (c.edges_subset_edgeSet he),
    fun bridge => (IsBridge.anti hG₀ bridge).notMem_edges_of_isCycle hc he⟩

/-- A graph is a forest if each of its edges is the only one across which some function `φ` changes. -/
theorem isAcyclic_of_forall_exists_jump
    (h : ∀ u v, G.Adj u v → ∃ φ : V → K, ∀ x y, G.Adj x y → (φ x = φ y ↔ s(x, y) ≠ s(u, v))) : G.IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.2 fun u v huv => isBridge_iff.2 fun round => ?_
  obtain ⟨φ, hφ⟩ := h u v huv
  -- Along the rest of a cycle `φ` is constant, so it cannot change across `uv`.
  refine (hφ u v huv).1 (round.apply_eq fun x y hxy => ?_) rfl
  rw [deleteEdges_adj] at hxy
  exact (hφ x y hxy.1).2 hxy.2

/-! ## The forest -/

/-- The rows of a nonsingular submatrix are independent forms: at some point, one of them alone is nonzero. -/
theorem exists_only_ne_zero [Field K] [Fintype σ] {A : Matrix ι σ K} {k : ℕ} {J : Fin k ↪ ι} {I : Fin k ↪ σ}
    (hdet : (A.submatrix J I).det ≠ 0) (r : Fin k) : ∃ y : σ → K, ∀ r', A (J r') ⬝ᵥ y = 0 ↔ r' ≠ r := by
  classical
  obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit) (Pi.single r 1)
  refine ⟨∑ s, Pi.single (I s) (z s), fun r' => ?_⟩
  have : ∑ s, A (J r') (I s) * z s = (Pi.single r 1 : Fin k → K) r' := congrFun hz r'
  simp [dotProduct_sum, this, Pi.single_apply]

/-- **Corollary 6.5.** -/
theorem outside_a_forest : OutsideAForest := by
  classical
  intro K _ _ V _ G _
  -- Split the matrix of the forms of the edges on cycles. Lemma 2.1 gives Hall's condition.
  obtain ⟨D, hD⟩ := exists_listing (onCycles G).edgeFinset
  have hinj : D.ends.Injective := hD ▸ Subtype.val_injective
  have hcycle : ∀ j, D.ends j ∈ (onCycles G).edgeSet := by simp [hD]
  have hall (J) : #J ≤ #(occurring (edgeForms K G D) J) := by
    have := sum_demand_le_occurring (K := K) hinj (fun j => edgeSet_subset_edgeSet.2 onCycles_le (hcycle j)) J
    simp only [min_eq_left (two_le_card_adjacentEdges (hcycle _)), sum_const, smul_eq_mul] at this
    omega
  obtain ⟨k, J, I, hdet, d, hd, hdc⟩ := exists_split_of_hall _ hall
  -- The forest is what remains of `G` without the edges that the permanent keeps.
  let G₀ := G.deleteEdges {e | ∃ j ∈ (univ.map J)ᶜ, D.ends j = e}
  have inDeterminant {u v} (h : (G₀ ⊓ onCycles G).Adj u v) : ∃ r, D.ends (J r) = s(u, v) := by
    rw [inf_adj, deleteEdges_adj] at h
    obtain ⟨j, hj⟩ : ∃ j, D.ends j = s(u, v) := ⟨⟨s(u, v), by simpa using h.2⟩, congrFun hD _⟩
    obtain ⟨r, -, rfl⟩ := mem_map.1 (by_contra fun hJ => h.1.2 ⟨j, mem_compl.2 hJ, hj⟩)
    exact ⟨r, hj⟩
  refine ⟨G₀, deleteEdges_le _,
    isAcyclic_of_inf_onCycles (deleteEdges_le _) (isAcyclic_of_forall_exists_jump (K := K) fun u v huv => ?_),
    fun a L hL => ?_⟩
  · obtain ⟨r, hr⟩ := inDeterminant huv
    obtain ⟨y, hy⟩ := exists_only_ne_zero hdet r
    refine ⟨vertexSum G y, fun u' v' huv' => ?_⟩
    obtain ⟨r', hr'⟩ := inDeterminant huv'
    rw [← hr, ← hr', hinj.ne_iff, J.injective.ne_iff, ← hy, edgeForms_dotProduct, sub_eq_zero]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hr'
    exacts [Iff.rfl, eq_comm]
  · obtain ⟨y, hy, hne⟩ := HasMonomialDividing.exists_weighting ⟨d, hd, fun e => (hdc e).trans (Nat.sub_le 1 _)⟩ a L hL
    refine ⟨y, hy, fun u v huv hout => ?_⟩
    obtain ⟨j, hj, hends⟩ := by_contra fun h => hout (deleteEdges_adj.2 ⟨huv, h⟩)
    exact hne j hj u v hends

end List123
