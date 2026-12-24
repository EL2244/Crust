import MatchingSDP.Polytopes.Faces

/-!
# From stable sets to perfect matchings

The stable sets of the line graph of `Γ` are the matchings of `Γ`. If `Γ` has bounded degree, then its line graph has
bounded degree too, and only a constant times as many vertices. We rename the edge `e` as a vertex `name e` of a
larger set `W`, whose other vertices are isolated.
-/

namespace MatchingSDP

open Finset SimpleGraph
open scoped Classical

variable {V W : Type} {Γ : SimpleGraph V} {Δ r : ℕ}

/-- The edges of `Γ` that a set of vertices of the line graph stands for. -/
def namedEdges (name : Γ.edgeSet ↪ W) (S : Set W) : Set (Sym2 V) := Subtype.val '' (name ⁻¹' S)

theorem isIndepSet_lineGraph {name : Γ.edgeSet ↪ W} {S : Set W} :
    (Γ.lineGraph.map name).IsIndepSet S ↔ Γ.IsMatching (namedEdges name S) := by
  rw [isMatching_iff]
  constructor
  · refine fun stable => ⟨Subtype.coe_image_subset .., ?_⟩
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ v ve vf
    by_contra ne
    have adj := map_adj_apply (f := name).2 (lineGraph_adj_iff_exists.2 ⟨mt (congrArg _) ne, v, ve, vf⟩)
    exact stable he hf adj.ne adj
  · rintro matching _ he _ hf - ⟨-, e, f, adj, rfl, rfl⟩
    obtain ⟨ne, v, ve, vf⟩ := lineGraph_adj_iff_exists.1 adj
    exact ne (Subtype.ext (matching.2 _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ v ve vf))

theorem degree_map_le [Γ.LocallyFinite] (degree : ∀ v, Γ.degree v ≤ Δ) (g : V ↪ W) (w : W)
    {_ : Fintype ((Γ.map g).neighborSet w)} : (Γ.map g).degree w ≤ Δ := by
  obtain isolated | pos := ((Γ.map g).degree w).eq_zero_or_pos
  · omega
  obtain ⟨_, -, v, _, -, rfl, -⟩ := (degree_pos_iff_exists_adj ..).1 pos
  have : (Γ.map g).neighborFinset (g v) = (Γ.neighborFinset v).map g := coe_injective (by simp [neighborSet_map])
  exact ((congrArg card this).trans (card_map g)).trans_le (degree v)

theorem degree_lineGraph_le [Γ.LocallyFinite] (degree : ∀ v, Γ.degree v ≤ Δ) (e : Γ.edgeSet)
    {_ : Fintype (Γ.lineGraph.neighborSet e)} : Γ.lineGraph.degree e ≤ 2 * Δ := by
  obtain ⟨u, v, ends⟩ := Sym2.exists.1 (⟨_, rfl⟩ : ∃ f, e.1 = f)
  calc _ ≤ #(Γ.incidenceFinset u ∪ Γ.incidenceFinset v) := by
        refine card_le_card_of_injOn Subtype.val (fun f hf => ?_) Subtype.val_injective.injOn
        simpa [ends, incidenceSet] using (lineGraph_adj_iff_exists.1 ((mem_neighborFinset ..).1 hf)).2
    _ ≤ Γ.degree u + Γ.degree v := (card_union_le ..).trans_eq (by simp)
    _ ≤ 2 * Δ := by linarith [degree u, degree v]

variable [Fintype V]

theorem two_mul_card_edges_le [DecidableRel Γ.Adj] (degree : ∀ v, Γ.degree v ≤ Δ) :
    2 * Fintype.card Γ.edgeSet ≤ Fintype.card V * Δ := by
  rw [card_edgeSet, ← sum_degrees_eq_twice_card_edges]
  exact sum_le_card_nsmul _ _ _ fun v _ => degree v

/-- `PM(Γ)` is a face of a projection of the stable set polytope of the line graph. -/
theorem HasFormulation.perfectMatching_of_stableSets {name : Γ.edgeSet ↪ W}
    (h : HasFormulation (stableSetPolytope (Γ.lineGraph.map name)) r) :
    HasFormulation (perfectMatchingPolytope Γ) r := by
  have projection := h.map (namedEdges name) (fun e => if he : e ∈ Γ.edgeSet then .proj (name ⟨e, he⟩) else 0)
    fun S _ e => by split_ifs with he <;> simp [incidence_apply, namedEdges, he]
  refine projection.perfectMatching_face (Set.forall_mem_image.2 fun S => isIndepSet_lineGraph.1) fun M hM => ?_
  have matching := (isPerfectMatching_iff.1 hM).1
  have eq : namedEdges name (name '' (Subtype.val ⁻¹' M)) = M := by
    rw [namedEdges, Set.preimage_image_eq _ name.injective]
    exact Set.image_preimage_eq_of_subset fun e he => ⟨⟨e, (isMatching_iff.1 matching).1 he⟩, rfl⟩
  exact ⟨_, isIndepSet_lineGraph.2 (eq.symm ▸ matching), eq⟩

end MatchingSDP
