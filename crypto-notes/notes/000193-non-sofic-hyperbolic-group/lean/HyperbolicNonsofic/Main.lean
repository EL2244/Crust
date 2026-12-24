import HyperbolicNonsofic.CentralExtension
import HyperbolicNonsofic.Metric
import HyperbolicNonsofic.NoFiniteQuotients
import HyperbolicNonsofic.SoficApproximations
import HyperbolicNonsofic.Topology
import HyperbolicNonsofic.TrueCovers

/-!
# The theorems of the introduction

Theorem 1.1 has two halves. Negative curvature (Sections 3 and 4) shows that `E` is hyperbolic and that `ζ ≠ 1`. The
dimension count (Sections 5 to 7) shows that finite sets cannot tell `ζ` from `1`, even approximately. Theorem 1.2
states the curvature and the count in terms of the complex. The file ends with the rest of Proposition 3.4, and with the
universal cover, on which the lamps do go out.
-/

namespace HyperbolicNonsofic

/-! ## Theorem 1.1 -/

theorem the_group : TheGroup := fun _ _ hI hT =>
  { hyperbolic := E.wordHyperbolic hT
    central := E.ζ_mem_center
    order_two := E.orderOf_ζ hT
    mem_of_finiteIndex := E.relations.mem_of_finiteIndex hI
    not_sofic := E.relations.not_sofic hI (E.ζ_ne_one hT) }

theorem main_theorem : MainTheorem := by
  obtain ⟨⟨I, hI⟩, T, hT⟩ := choices_exist
  exact ⟨E I T, inferInstance, ζ I T, the_group I T hI hT⟩

/-! ## Its consequences -/

namespace IsCounterexample

variable {Γ : Type} [Group Γ] {z : Γ} (h : IsCounterexample Γ z)
include h

theorem ne_one : z ≠ 1 := fun e => by simpa [e] using h.order_two

theorem not_residuallyFinite : ¬ Group.ResiduallyFinite Γ := fun residual =>
  h.ne_one (Group.residuallyFinite_iff_forall_finiteIndex.1 residual z h.mem_of_finiteIndex)

theorem not_torsionFree (H : Subgroup Γ) (finite : H.FiniteIndex) : ¬ TorsionFree H := fun free =>
  h.ne_one <| congrArg Subtype.val <| free ⟨z, h.mem_of_finiteIndex H finite⟩ (by simp [← orderOf_pos_iff, h.order_two])

end IsCounterexample

theorem the_group_is_not_residually_finite : TheGroupIsNotResiduallyFinite := fun I T hI hT =>
  have h := the_group I T hI hT
  ⟨h.not_residuallyFinite, E.isFinitelyPresented, h.not_torsionFree⟩

theorem neither_residually_finite_nor_sofic : NeitherResiduallyFiniteNorSofic := by
  obtain ⟨⟨I, hI⟩, T, hT⟩ := choices_exist
  have h := the_group I T hI hT
  have h' := the_group_is_not_residually_finite I T hI hT
  exact ⟨E I T, inferInstance, h.hyperbolic, h'.1, h.not_sofic, h'.2⟩

theorem no_finite_quotients : NoFiniteQuotients := by
  obtain ⟨E, _, _, h⟩ := main_theorem
  exact exists_no_finite_quotients h.hyperbolic h.not_residuallyFinite

/-! ## Theorem 1.2 -/

open TriangleComplex in
/-- **Proposition 3.4, first part.** The metric glued from triangles with angles π/4, π/3 and π/3 gives `X` its
topology, makes each triangle a copy of the model, and is locally CAT(−1). -/
theorem glued_metric_X : have := Fact.mk (skeleton_X ▸ connected_X : cosetComplex.graph.Connected)
    cosetComplex.toSimplicial = X ∧ IsHomeomorph (Space.ofRealization (Y := cosetComplex)) ∧
    (∀ p q : cosetComplex.Space, p.SameTriangle q → dist p q = dist (p.fold 0) (q.fold 0)) ∧
    @LocallyCATMinusOne cosetComplex.Space cosetComplex_negativelyCurved.gluedMetric :=
  have := Fact.mk (skeleton_X ▸ connected_X : cosetComplex.graph.Connected)
  ⟨cosetComplex_toSimplicial, (Space.homeomorph cosetComplex_negativelyCurved).isHomeomorph, fun _ _ h => h.dist_eq 0,
    cosetComplex_negativelyCurved.locallyCATMinusOne⟩

theorem metric_X : X.HasLocallyCATMinusOneMetric :=
  cosetComplex_toSimplicial ▸ cosetComplex_negativelyCurved.hasLocallyCATMinusOneMetric (skeleton_X ▸ connected_X)

theorem the_complex : TheComplex :=
  ⟨card_triangles_X, connected_X, dimension_X, metric_X, fun _ => farFromCoboundaries⟩

theorem covers_theorem : CoversTheorem := by
  obtain ⟨I, hI⟩ := choices_exist.1
  obtain ⟨-, connected, dimension, metric, far⟩ := the_complex
  exact ⟨Vertex, inferInstance, inferInstance, X, cochain I, connected, dimension, metric, far I hI⟩

/-! ## The fundamental group and the universal cover -/

theorem aspherical : Aspherical := by
  classical
  obtain ⟨T, hT⟩ := choices_exist.2
  have quotient := hT.presentation.isQuotientCoveringMap
  rw [Aspherical, ← cosetComplex_toSimplicial]
  exact ⟨_, _, _, quotient.isCoveringMap, quotient.surjective,
    hT.presentation.contractibleSpace_cover cosetComplex_negativelyCurved⟩

theorem fundamental_group : TheFundamentalGroup := fun T hT =>
  have := Classical.decEq (Λ T)
  ⟨cosetComplex_toSimplicial ▸ hT.presentation.nonempty_mulEquiv_fundamentalGroup cosetComplex_negativelyCurved,
    hT.presentation.torsionFree cosetComplex_negativelyCurved,
    hT.presentation.wordHyperbolic cosetComplex_negativelyCurved⟩

/-- The lamps go out on the universal cover, which is therefore infinite, by Theorem 1.2. -/
theorem lamps_go_out_at_infinity : LampsGoOutAtInfinity := by
  classical
  obtain ⟨⟨I, hI⟩, T, hT⟩ := choices_exist
  have P := hT.presentation
  have curved := P.negativelyCurved_cover cosetComplex_negativelyCurved
  have out (I) := P.simplyConnected_cover.exists_mismatches_eq_empty curved.nonpositive Prod.fst (cochain I)
  have infinite : Infinite (Vertex × Λ T) := not_finite_iff_infinite.1 fun _ => by
    have := Fintype.ofFinite (Vertex × Λ T)
    have := P.connected_cover.nonempty
    obtain ⟨β, hβ⟩ := out I
    have far := farFromCoboundaries hI _ _ _ (cosetComplex_toSimplicial ▸ P.isCover) β
    rw [hβ, Set.ncard_empty, Nat.cast_zero] at far
    exact far.not_ge (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  rw [LampsGoOutAtInfinity, ← cosetComplex_toSimplicial]
  exact ⟨Vertex × Λ T, inferInstance, _, _, P.isCover.map, infinite, P.isCover, fun _ _ => rfl,
    P.isQuotientCoveringMap.isCoveringMap, P.contractibleSpace_cover cosetComplex_negativelyCurved,
    P.cover.skeleton_toSimplicial ▸ P.simplyConnected_cover.isHyperbolic curved,
    P.simplyConnected_cover.exists_mismatches_eq_empty curved.nonpositive id, out⟩

end HyperbolicNonsofic
