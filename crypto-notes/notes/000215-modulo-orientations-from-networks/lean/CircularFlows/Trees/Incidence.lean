import CircularFlows.Trees.Bases
import CircularFlows.Graphs.Strength
import Shared.Algebra.Graphs.Cycles
import Shared.LinearAlgebra.Subspaces

/-! # The edges of a graph as integer vectors

Linear combinations are boundaries, bases are spanning trees, and the partition inequalities are inequalities on ranks. -/

namespace CircularFlows.Multigraph
open CircularFlows Finset Module Submodule

variable {V E : Type} [DecidableEq V] (G : Multigraph V E) (v₀ : V)

/-- The vector `b_e` of the paper: the boundary of the edge `e`, on the vertices other than `v₀`. -/
def incidence (e : E) (u : {v // v ≠ v₀}) : ℤ := (if G.tail e = u then 1 else 0) - if G.head e = u then 1 else 0

theorem sum_smul_incidence [Fintype E] (g : E → ℝ) (u : {v // v ≠ v₀}) :
    (∑ e, g e • toReal (G.incidence v₀ e)) u = G.boundary g u := by
  simp [boundary_eq, incidence, toReal, mul_sub, apply_ite (Int.cast : ℤ → ℝ)]

/-- The unit vector of a vertex, which for `v₀` is zero. -/
private def unit (v : V) : {v // v ≠ v₀} → ℝ := fun u => if v = u then 1 else 0

private theorem unit_self : unit v₀ v₀ = 0 := funext fun u => ite_eq_right u.2.symm

private theorem unit_coe (u : {v // v ≠ v₀}) : unit v₀ u = Pi.single u 1 := by
  ext w
  simp only [unit, Pi.single_apply, Subtype.ext_iff, eq_comm]

private theorem incidence_eq (e : E) : toReal (G.incidence v₀ e) = unit v₀ (G.tail e) - unit v₀ (G.head e) := by
  ext; simp [incidence, toReal, unit, apply_ite (Int.cast : ℤ → ℝ)]

variable {G} [Fintype V]

theorem PartitionInequalities.rankInequalities [Fintype E] [DecidableEq E] {s : E → ℝ} (h : G.PartitionInequalities s)
    (nonneg : ∀ e, 0 ≤ s e) : RankInequalities (G.incidence v₀) s := by
  classical
  intro S
  -- Two vertices lie in the same part if their unit vectors agree modulo the span of `S`.
  let W := spanOf (G.incidence v₀) S
  let P (v : V) := W.mkQ (unit v₀ v)
  have outside : G.crossing P ⊆ Sᶜ := fun e he => mem_compl.2 fun hS =>
    G.mem_crossing.1 he ((Submodule.Quotient.eq W).2 (incidence_eq G v₀ e ▸ mem_spanOf hS))
  -- The parts other than that of `v₀` span the quotient.
  have spans : span ℝ ((univ.image P).erase 0 : Set (_ ⧸ W)) = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨x, rfl⟩ := W.mkQ_surjective x
    rw [show x = ∑ u, x u • unit v₀ u by ext; simp [unit_coe, Pi.single_apply], map_sum]
    refine sum_mem fun u _ => ?_
    rw [map_smul]
    refine smul_mem _ _ ?_
    by_cases zero : W.mkQ (unit v₀ u) = 0
    · rw [zero]; exact zero_mem _
    · exact subset_span (mem_erase.2 ⟨zero, mem_image_of_mem P (mem_univ _)⟩)
  have few := finrank_span_finset_le_card (R := ℝ) ((univ.image P).erase 0)
  rw [Set.finrank, spans, finrank_top] at few
  have parts := card_erase_add_one (s := univ.image P) (a := 0) (mem_image.2 ⟨v₀, mem_univ _, by simp [P, unit_self]⟩)
  have dimensions := W.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card] at dimensions
  have : (Fintype.card {v // v ≠ v₀} + 1 : ℝ) ≤ #(univ.image P) + finrank ℝ W := by norm_cast; omega
  linarith [h.image P, sum_le_sum_of_subset_of_nonneg outside fun e _ _ => nonneg e]

/-- The vectors of some edges span the space if and only if these edges connect all the vertices. -/
theorem spanOf_incidence_eq_top_iff {T : Finset E} : spanOf (G.incidence v₀) T = ⊤ ↔ (G.restrict T).IsConnected := by
  classical
  let H := G.restrict T
  refine ⟨fun spans => (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨v₀, fun v => ?_⟩, fun connected => ?_⟩
  · -- The indicator of the vertices that `v₀` cannot reach is orthogonal to the vectors, so it is zero.
    let φ (v : V) : ℝ := if H.toSimpleGraph.Reachable v₀ v then 0 else 1
    have value (v : V) : unit v₀ v ⬝ᵥ (fun u => φ u) = φ v := by
      by_cases hv : v = v₀
      · simp [hv, unit_self, φ]
      · simp [unit_coe v₀ ⟨v, hv⟩]
    have perp : (fun u : {v // v ≠ v₀} => φ u) ∈ (⊤ : Submodule ℝ ({v // v ≠ v₀} → ℝ)).perp := by
      rw [← spans, spanOf, mem_perp_span]
      rintro _ ⟨e, he, rfl⟩
      simp only [Function.comp_apply, incidence_eq, sub_dotProduct, value, sub_eq_zero]
      have edge := H.reachable_tail_head ⟨e, he⟩
      exact if_congr ⟨(·.trans edge), (·.trans edge.symm)⟩ rfl rfl
    simpa [φ] using (value v).symm.trans (mem_perp.1 perp _ trivial)
  · -- Modulo the span, the unit vectors at the two ends of an edge agree, so they are all zero.
    let W := spanOf (G.incidence v₀) T
    refine (eq_top_iff_forall_basis_mem (Pi.basisFun ℝ _)).2 fun u => ?_
    have same := H.apply_eq_of_reachable (f := fun v => W.mkQ (unit v₀ v))
      (fun e => (Submodule.Quotient.eq W).2 ((congrArg (· ∈ W) (incidence_eq G v₀ e)).mp (mem_spanOf e.2)))
      (connected.preconnected u v₀)
    simpa [unit_self, unit_coe] using same

omit [DecidableEq V] in
/-- A connected graph has no cycle if and only if it has one edge fewer than vertices. -/
theorem isSpanningTree_iff {T : Finset E} : G.IsSpanningTree T ↔ (G.restrict T).IsConnected ∧ #T + 1 = Fintype.card V :=
  and_congr_right fun connected => by
    rw [Multigraph.isAcyclic_iff_card, SimpleGraph.connected_iff_card_connectedComponent.1 connected]
    simp

/-- **The bases are the spanning trees.** -/
theorem isBasis_incidence_iff {T : Finset E} : IsBasis (G.incidence v₀) T ↔ G.IsSpanningTree T := by
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  rw [isBasis_iff_spanOf, isSpanningTree_iff, spanOf_incidence_eq_top_iff, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact and_congr_right fun _ => by omega

end CircularFlows.Multigraph
