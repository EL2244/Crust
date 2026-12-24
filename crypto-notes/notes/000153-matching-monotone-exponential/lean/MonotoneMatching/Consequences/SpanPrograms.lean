import MonotoneMatching.Consequences.Components

/-! # Corollary 5.2(a): a span program with one vector for each edge -/

namespace MonotoneMatching

/-- The vectors are `e_u + e_w` for the edges `uw` of `Γ`, and the target is the all-ones vector. -/
theorem exists_spanProgram (F : Type) [Field F] {n : ℕ} (pos : 1 ≤ n) (Γ : BipartiteGraph (Fin n)) :
    ∃ S : SpanProgram F (Fin n × Fin n), S.size = Γ.ncard ∧ Set.range S.label = Γ ∧ ∀ X ⊆ Γ, (S.Accepts X ↔ SpansOnes F X) := by
  -- Number the edges, and number the vertices of both sides.
  have edge : Fin Γ.ncard ≃ Γ := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq Γ)).symm
  let numbered : (Fin n ⊕ Fin n → F) ≃ₗ[F] Fin (n + n) → F := .funCongrLeft F F finSumFinEquiv.symm
  let S : SpanProgram F (Fin n × Fin n) :=
    { size := Γ.ncard
      dim := n + n
      vector := fun r => numbered (edgeVector F (edge r).1)
      label := fun r => edge r
      target := numbered 1
      target_ne_zero := fun eq => one_ne_zero (α := F) (congrFun eq ⟨0, by omega⟩) }
  refine ⟨S, rfl, (edge.surjective.range_comp Subtype.val).trans Subtype.range_val, fun X inside => ?_⟩
  have available : S.vector '' {r | S.label r ∈ X} = numbered '' (edgeVector F '' X) := by
    refine Set.ext fun v => ⟨fun ⟨r, hr, hv⟩ => ⟨_, ⟨_, hr, rfl⟩, hv⟩, ?_⟩
    rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨edge.symm ⟨e, inside he⟩, by simpa [S], by simp only [S, Equiv.apply_symm_apply]⟩
  rw [SpanProgram.Accepts, available]
  exact Submodule.apply_mem_span_image_iff_mem_span (f := numbered.toLinearMap) numbered.injective

end MonotoneMatching
