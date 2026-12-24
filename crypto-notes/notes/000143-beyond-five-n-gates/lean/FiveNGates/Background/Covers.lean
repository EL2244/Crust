import Bisection.Transfer.Cover

/-!
# The lifts of a half-edge

Note 000216 on cubic graphs unrolls a cubic multigraph into the tree, and shows that a deck transformation takes any lift
of a vertex to any other. We need the same for half-edges. The edge `e` has the two halves `.inl e` and `.inr e`.
-/

namespace FiveNGates

open Finset
open Bisection hiding Vertex

variable {V E : Type} {G : Multigraph V E}

/-- A deck transformation takes any lift of a half-edge to any other. -/
theorem exists_deck_of_half {π π' : Cover G} {v v' : Bisection.Vertex} {i i' : Fin 3}
    (lifts : π'.half v' i' = π.half v i) :
    ∃ γ : tree ≃g tree, γ v = v' ∧ γ (v.step i) = v'.step i' ∧ ∀ u, π'.vertex (γ u) = π.vertex u := by
  have same : π'.vertex v' = π.vertex v := by rw [← π'.endpoint_half v' i', lifts, π.endpoint_half]
  obtain ⟨g, rfl, there⟩ := π.exists_carries π' same
  obtain ⟨g', start, back⟩ := π'.exists_carries π same.symm
  have left := there.leftInverse back start
  refine ⟨⟨⟨g, g', left, back.leftInverse there (congrArg g start)⟩,
    fun {a b} => ⟨fun adj => left a ▸ left b ▸ back.adj adj, there.adj⟩⟩, rfl, ?_, fun u => ?_⟩
  · obtain ⟨j, matched, step⟩ := there v i
    rwa [π'.injective _ (lifts.trans matched.symm)]
  · obtain ⟨j, matched, -⟩ := there u 0
    exact (π'.endpoint_half (g u) j).symm.trans (matched ▸ π.endpoint_half u 0)

variable [Fintype E]

/-- Every half-edge has a lift. -/
theorem exists_half (cubic : G.IsRegularOfDegree 3) (h : E ⊕ E) :
    ∃ (π : Cover G) (v : Bisection.Vertex) (i : Fin 3), π.half v i = h := by
  obtain ⟨π, above⟩ := exists_cover cubic (endpoint G h)
  exact ⟨π, root, (π.exists_half_iff root h).2 above.symm⟩

/-- A sum over the half-edges is nonnegative if it is so around each vertex of the tree. -/
theorem sum_half_nonneg [Fintype V] (cubic : G.IsRegularOfDegree 3) {φ : E ⊕ E → ℝ}
    (around : ∀ (π : Cover G) v, 0 ≤ ∑ i, φ (π.half v i)) : 0 ≤ ∑ e, (φ (.inl e) + φ (.inr e)) := by
  classical
  rw [sum_add_distrib, ← Fintype.sum_sum_type, ← sum_fiberwise univ (endpoint G)]
  refine sum_nonneg fun w _ => ?_
  obtain ⟨π, rfl⟩ := exists_cover cubic w
  refine (around π root).trans_eq ?_
  rw [← sum_image fun _ _ _ _ eq => π.injective root eq]
  exact sum_congr (ext fun h => by simp [π.exists_half_iff]) fun _ _ => rfl

end FiveNGates
