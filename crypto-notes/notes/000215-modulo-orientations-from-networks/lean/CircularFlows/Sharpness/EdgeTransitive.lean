import CircularFlows.TreePacking

/-! # The strength of an edge-transitive graph

By symmetry, every edge lies in the same number of spanning trees. So equal weights on all the spanning trees form a packing
that fills every edge. -/

namespace CircularFlows
open CircularFlows Finset

namespace Multigraph
variable {V E : Type} {G : Multigraph V E}

/-- If there are no parallel edges, an automorphism is given by its effect on the vertices. It is enough to take one edge to
every other. -/
theorem isEdgeTransitive_of_injective [Finite E] (simple : G.ends.Injective) (a₀ : E)
    (h : ∀ a, ∃ σ : Equiv.Perm V, G.ends a = (G.ends a₀).map σ ∧ ∀ e, ∃ e', G.ends e' = (G.ends e).map σ) :
    G.IsEdgeTransitive := by
  have onto (a) : ∃ (σ : Equiv.Perm V) (π : Equiv.Perm E), (∀ e, G.ends (π e) = (G.ends e).map σ) ∧ π a₀ = a := by
    obtain ⟨σ, moves, preserves⟩ := h a
    choose π hπ using preserves
    have : π.Injective := fun e e' same => simple (Sym2.map.injective σ.injective (by rw [← hπ, ← hπ, same]))
    exact ⟨σ, .ofBijective π this.bijective_of_finite, hπ, simple ((hπ a₀).trans moves.symm)⟩
  intro a b
  obtain ⟨σ, π, ends, rfl⟩ := onto a
  obtain ⟨σ', π', ends', rfl⟩ := onto b
  exact ⟨σ' * σ⁻¹, π' * π⁻¹, π.surjective.forall.2 fun e => by simp [ends, ends', Sym2.map_map], by simp⟩

variable [Fintype V]

/-- An automorphism takes spanning trees to spanning trees. -/
theorem IsSpanningTree.map {T : Finset E} (tree : G.IsSpanningTree T) {σ : Equiv.Perm V} {π : Equiv.Perm E}
    (ends : ∀ e, G.ends (π e) = (G.ends e).map σ) : G.IsSpanningTree (T.map π.toEmbedding) := by
  rw [isSpanningTree_iff] at tree ⊢
  refine ⟨SimpleGraph.Connected.map ⟨σ, ?_⟩ σ.surjective tree.1, by simpa using tree.2⟩
  rintro u v ⟨⟨e, he⟩, ne⟩
  exact ⟨⟨⟨π e, mem_map_of_mem _ e.2⟩, (ends e).trans (congrArg (Sym2.map σ) he)⟩, σ.injective.ne ne⟩

theorem IsConnected.exists_spanningTree [Fintype E] (connected : G.IsConnected) : ∃ T : Finset E, G.IsSpanningTree T := by
  obtain ⟨T, acyclic, -, reachable⟩ := G.exists_spanningForest
  have := connected.nonempty
  exact ⟨T, ⟨fun u v => (reachable u v).2 (connected.preconnected u v)⟩, acyclic⟩

end Multigraph

theorem strength_of_edge_transitive : StrengthOfEdgeTransitive := by
  classical
  intro V E _ _ _ G connected transitive
  have pos : (0 : ℝ) < Fintype.card V - 1 := sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)
  apply le_antisymm
  · -- The partition into single vertices.
    exact (le_div_iff₀ pos).2
      ((G.strength_mul_le Fintype.one_lt_card (Fintype.equivFin V).surjective).trans (Nat.cast_le.2 (card_le_univ _)))
  let Trees := {T : Finset E // G.IsSpanningTree T}
  have : Nonempty Trees := nonempty_subtype.2 connected.exists_spanningTree
  -- All edges lie in equally many trees, and each tree has |V| - 1 edges.
  have same (a b : E) : #{T : Trees | a ∈ T.1} ≤ #{T : Trees | b ∈ T.1} := by
    obtain ⟨σ, π, ends, rfl⟩ := transitive a b
    exact card_le_card_of_injOn (fun T => ⟨_, T.2.map ends⟩) (fun T => by simp)
      fun T _ T' _ eq => Subtype.ext (map_injective π.toEmbedding (congrArg Subtype.val eq))
  have count (a : E) : (Fintype.card E * #{T : Trees | a ∈ T.1} : ℝ) ≤ Fintype.card Trees * (Fintype.card V - 1) := calc
    _ ≤ ∑ b, (#{T : Trees | b ∈ T.1} : ℝ) := by exact_mod_cast card_nsmul_le_sum univ _ _ fun b _ => same a b
    _ = ∑ T : Trees, (#T.1 : ℝ) := by simp only [natCast_card_filter]; rw [sum_comm]; simp
    _ = ∑ _ : Trees, (Fintype.card V - 1 : ℝ) := sum_congr rfl fun T _ => by simp [← (Multigraph.isSpanningTree_iff.1 T.2).2]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  refine le_of_eq_of_le ?_ (Multigraph.sum_le_strength (T := fun T : Trees => T.1)
    (x := fun _ => Fintype.card E / (Fintype.card Trees * (Fintype.card V - 1))) (·.2) (fun _ => by positivity) fun a => ?_)
  · rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_one (by positivity), mul_comm]
    simpa using count a

end CircularFlows
