import CircularFlows.Rounding

/-! # The bound 4k + 2 for the simple graphs of Mathlib

Mathlib defines edge-connectivity by deleting edges, and we define it by cuts. The two agree. -/

namespace CircularFlows
open CircularFlows Finset

theorem Multigraph.isEdgeConnected_iff {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} (simple : G.ends.Injective)
    {l : ℕ} : G.IsEdgeConnected l ↔ G.toSimpleGraph.IsEdgeConnected l := by
  have size (S : Finset V) : (G.ends '' G.cut S).encard = #(G.cut S) := by simp [simple.encard_image]
  refine ⟨fun connected u v deleted few => SimpleGraph.preconnected_iff_forall_cut.2 (fun S u hu v hv => ?_) u v,
    fun connected S u hu v hv => not_lt.1 fun few => ?_⟩
  · -- Some edge of each cut survives.
    lift S to Finset V using S.toFinite
    obtain ⟨_, ⟨e, across, rfl⟩, survives⟩ : ∃ z ∈ G.ends '' G.cut S, z ∉ deleted := Set.not_subset.1 fun subset =>
      few.not_ge ((Nat.cast_le.2 (connected S u hu v hv)).trans (size S ▸ Set.encard_le_encard subset))
    replace across := G.mem_cut.1 across
    have adj : (G.toSimpleGraph.deleteEdges deleted).Adj (G.tail e) (G.head e) :=
      SimpleGraph.deleteEdges_adj.2 ⟨⟨⟨e, rfl⟩, fun loop => by simp [loop] at across⟩, survives⟩
    by_cases inside : G.head e ∈ S
    exacts [⟨_, inside, _, fun h => across.1 h inside, adj.symm⟩, ⟨_, across.2 inside, _, inside, adj⟩]
  · -- No walk leaves `S` once its cut is deleted.
    obtain ⟨a, ha, b, hb, adj⟩ :=
      (connected u v ((size S).trans_lt (Nat.cast_lt.2 few))).exists_boundary_edge (S := S) hu hv
    obtain ⟨⟨⟨e, ends⟩, -⟩, survives⟩ := SimpleGraph.deleteEdges_adj.1 adj
    refine survives ⟨e, G.mem_cut.2 ?_, ends⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := G.ends_eq_iff.1 ends
    exacts [iff_of_true ha hb, iff_of_false hb (not_not.2 ha)]

namespace Multigraph
variable {V E : Type} [Fintype E] {D G : Multigraph V E}

/-- Without parallel edges, counting the neighbors is the same as counting the edges. -/
theorem outDegree_eq_ncard (simple : D.ends.Injective) (v : V) :
    D.outDegree v = {w | ∃ e, D.tail e = v ∧ D.head e = w}.ncard := by
  rw [outDegree, ← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun e _ => D.head e) (by grind) (fun e e' _ _ _ => simple (by grind [Multigraph.ends])) (by grind)

theorem inDegree_eq_ncard (simple : D.ends.Injective) (v : V) :
    D.inDegree v = {u | ∃ e, D.tail e = u ∧ D.head e = v}.ncard := by
  rw [inDegree, ← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun e _ => D.tail e) (by grind) (fun e e' _ _ _ => simple (by grind [Multigraph.ends])) (by grind)

/-- An orientation in the terms of Mathlib is one in ours. -/
theorem hasModuloOrientation_of_digraph (simple : G.IsSimple) {m : ℕ} {D : Digraph V}
    (same : D.toSimpleGraphInclusive = G.toSimpleGraph) (oneWay : ∀ u v, D.Adj u v → ¬D.Adj v u)
    (balanced : ∀ v, {w | D.Adj v w}.ncard ≡ {u | D.Adj u v}.ncard [MOD m]) : G.HasModuloOrientation m := by
  classical
  let H := G.reverse fun e => ¬D.Adj (G.tail e) (G.head e)
  have orients : H.IsOrientationOf G := G.reverse_isOrientationOf _
  have along (e) : D.Adj (H.tail e) (H.head e) := by
    have : D.toSimpleGraphInclusive.Adj (G.tail e) (G.head e) := same ▸ ⟨⟨e, rfl⟩, simple.1 e⟩
    by_cases h : D.Adj (G.tail e) (G.head e)
    · simpa [H, reverse, h]
    · simpa [H, reverse, h] using this.2.resolve_left h
  have adj (u v) : (∃ e, H.tail e = u ∧ H.head e = v) ↔ D.Adj u v := by
    refine ⟨by rintro ⟨e, rfl, rfl⟩; exact along e, fun h => ?_⟩
    have : G.toSimpleGraph.Adj u v := same ▸ ⟨fun eq => oneWay u v h (eq ▸ h), .inl h⟩
    obtain ⟨e, ends⟩ := this.1
    obtain forward | ⟨rfl, rfl⟩ := H.ends_eq_iff.1 ((orients e).trans ends)
    exacts [⟨e, forward⟩, absurd (along e) (oneWay _ _ h)]
  have injective : H.ends.Injective := (funext orients : H.ends = G.ends) ▸ simple.2
  refine ⟨H, orients, fun v => ?_⟩
  simp only [outDegree_eq_ncard injective, inDegree_eq_ncard injective, adj]
  exact Int.natCast_modEq_iff.2 (balanced v)

/-- An orientation in our terms is one in the terms of Mathlib. -/
theorem IsOrientationOf.digraph (orients : D.IsOrientationOf G) (simple : G.IsSimple) {m : ℕ}
    (balanced : D.IsBalancedModulo m) : let A : Digraph V := ⟨fun u v => ∃ e, D.tail e = u ∧ D.head e = v⟩
    A.toSimpleGraphInclusive = G.toSimpleGraph ∧ (∀ u v, A.Adj u v → ¬A.Adj v u) ∧
      ∀ v, {w | A.Adj v w}.ncard ≡ {u | A.Adj u v}.ncard [MOD m] := by
  replace orients : D.ends = G.ends := funext orients
  have injective : D.ends.Injective := orients ▸ simple.2
  refine ⟨?_, ?_, fun v => ?_⟩
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ← exists_or, ← D.ends_eq_iff, orients]
    exact and_comm
  · rintro _ _ ⟨e, rfl, rfl⟩ ⟨e', tail, head⟩
    obtain rfl : e' = e := injective (D.ends_eq_iff.2 (.inr ⟨tail, head⟩))
    obtain ⟨first, second⟩ | ⟨first, second⟩ := G.ends_eq_iff.1 (congrFun orients e').symm <;>
      exact simple.1 e' (by rw [first, second, tail])
  · exact outDegree_eq_ncard injective v ▸ inDegree_eq_ncard injective v ▸ Int.natCast_modEq_iff.1 (balanced v)

end Multigraph

/-- Every simple graph of Mathlib comes from one of ours. -/
theorem exists_toSimpleGraph_eq {V : Type} (G : SimpleGraph V) :
    ∃ H : Multigraph V G.edgeSet, H.IsSimple ∧ H.toSimpleGraph = G := by
  obtain ⟨H, ends⟩ : ∃ H : Multigraph V G.edgeSet, H.ends = Subtype.val :=
    ⟨⟨fun e => e.1.out.1, fun e => e.1.out.2⟩, funext fun e => e.1.out_eq⟩
  exact ⟨H, ⟨fun e => (G.mem_edgeSet.1 (show H.ends e ∈ _ from ends ▸ e.2)).ne, ends ▸ Subtype.val_injective⟩,
    by rw [Multigraph.toSimpleGraph, ends, Subtype.range_val, G.fromEdgeSet_edgeSet]⟩

theorem modulo_orientations_of_simple_graphs : ModuloOrientationsOfSimpleGraphs := by
  classical
  intro V _ G k connected
  obtain ⟨H, simple, same⟩ := exists_toSimpleGraph_eq G
  obtain ⟨D, orients, balanced, strong⟩ := modulo_orientations V _ H k
    ((Multigraph.isEdgeConnected_iff simple.2).2 (by rwa [same]))
  obtain ⟨edges, oneWay, degrees⟩ := orients.digraph simple balanced
  exact ⟨_, edges.trans same, oneWay, degrees, strong⟩

end CircularFlows
