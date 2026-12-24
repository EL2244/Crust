import MonotoneMatching.Graph.Bipartite

/-!
# The span of the edges, and connected components

The all-ones vector is a combination of the vectors `e_u + e_w` of the edges exactly if, in every connected component, the numbers
of left and right vertices are equal in the field. Over `𝔽₂` this says that every component has an even number of vertices.
-/

namespace MonotoneMatching

open Finset SimpleGraph

variable {F V : Type} [Field F] {X : BipartiteGraph V}

/-- The vector `e_u + e_w` of the edge `uw`. -/
abbrev edgeVector (F : Type) [Field F] [DecidableEq V] (e : V × V) : V ⊕ V → F :=
  Pi.single (.inl e.1) 1 + Pi.single (.inr e.2) 1

/-- Every combination of edges has the same sum on the two sides of a union of components. -/
theorem SpansOnes.balanced [DecidableEq V] (h : SpansOnes F X) {L R : Finset V} (closed : ∀ e ∈ X, e.1 ∈ L ↔ e.2 ∈ R) :
    (#L : F) = #R := by
  have sums (f) (hf : f ∈ Submodule.span F (edgeVector F '' X)) : ∑ u ∈ L, f (.inl u) = ∑ w ∈ R, f (.inr w) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨e, he, rfl⟩ := hf
      by_cases hR : e.2 ∈ R <;> simp [Pi.single_apply, closed e he, hR]
    | zero => simp
    | add f g _ _ hf hg => simp only [Pi.add_apply, sum_add_distrib, hf, hg]
    | smul c f _ hf => simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hf]
  simpa using sums _ h

/-- The sign of a vertex is `1` on the left and `-1` on the right. -/
private def sign (F : Type) [Field F] : V ⊕ V → F := Sum.elim 1 (-1)

/-- The alternating sum of the edges of a path leaves only its two ends. -/
private theorem ends_mem_span [DecidableEq V] {a b : V ⊕ V} (h : (toSimpleGraph X).Reachable a b) :
    (sign F a • Pi.single a 1 - sign F b • Pi.single b 1 : V ⊕ V → F) ∈ Submodule.span F (edgeVector F '' X) := by
  have edge {u w} (he : (u, w) ∈ X) := Submodule.subset_span (R := F) (Set.mem_image_of_mem (edgeVector F) he)
  obtain ⟨path⟩ := h
  induction path with
  | nil => simp
  | @cons a c b adj _ ih =>
    rw [← sub_add_sub_cancel _ (sign F c • Pi.single c 1)]
    refine add_mem ?_ ih
    match a, c with
    | .inl _, .inl _ | .inr _, .inr _ => simp at adj
    | .inl _, .inr _ => simpa [sign] using edge (adj_inl_inr.1 adj)
    | .inr _, .inl _ => exact sub_mem_comm_iff.1 (by simpa [sign] using edge (adj_inr_inl.1 adj))

/-- If the signs in each component add up to zero, then the all-ones vector is a combination of the paths from all vertices to
the roots of their components. -/
private theorem spansOnes_of_sum_sign [Fintype V] [DecidableEq V] [DecidableRel (toSimpleGraph X).Adj]
    (h : ∀ a, ∑ b with (toSimpleGraph X).Reachable a b, sign F b = 0) : SpansOnes F X := by
  classical
  let component := (toSimpleGraph X).connectedComponentMk
  let signed (a : V ⊕ V) : V ⊕ V → F := sign F a • Pi.single a 1
  have roots : ∑ a, sign F a • signed (component a).out = 0 := by
    refine (sum_fiberwise _ component _).symm.trans (Fintype.sum_eq_zero _ <| ConnectedComponent.ind fun a => ?_)
    rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], ← sum_smul,
      filter_congr fun b _ => eq_comm.trans ConnectedComponent.eq, h, zero_smul]
  have ones : ∑ a, sign F a • signed a = 1 := by
    rw [← univ_sum_single (1 : V ⊕ V → F)]
    exact sum_congr rfl fun a _ => by cases a <;> simp [signed, sign]
  have paths : ∑ a, sign F a • (signed a - signed (component a).out) ∈ Submodule.span F (edgeVector F '' X) :=
    sum_mem fun a _ => Submodule.smul_mem _ _ (ends_mem_span (ConnectedComponent.exact (component a).out_eq.symm))
  simp only [smul_sub, sum_sub_distrib, ones, roots, sub_zero] at paths
  exact paths

/-- **The function of Corollary 5.2** tests whether, in every connected component, the numbers of left and right vertices are
equal in `F`. -/
theorem spansOnes_iff [Fintype V] [DecidableEq V] : SpansOnes F X ↔ ∀ a,
    ({u | (toSimpleGraph X).Reachable a (.inl u)}.ncard : F) = {w | (toSimpleGraph X).Reachable a (.inr w)}.ncard := by
  classical
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  constructor
  · refine fun h a => h.balanced fun e he => ?_
    have adj : (toSimpleGraph X).Adj (.inl e.1) (.inr e.2) := adj_inl_inr.2 he
    simp only [mem_filter_univ]
    exact ⟨(·.trans adj.reachable), (·.trans adj.reachable.symm)⟩
  · refine fun h => spansOnes_of_sum_sign fun a => ?_
    rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
    simp [sign, h a]

/-- Over `𝔽₂` it is the odd factor function. -/
theorem spansOnes_zmod_two [Fintype V] [DecidableEq V] : SpansOnes (ZMod 2) X ↔ AllComponentsEven X := by
  have count (p : V ⊕ V → Prop) : {b | p b}.ncard = {u | p (.inl u)}.ncard + {w | p (.inr w)}.ncard :=
    (Nat.card_congr (Equiv.subtypeSum (p := p))).trans Nat.card_sum
  rw [spansOnes_iff, AllComponentsEven, ConnectedComponent.forall]
  refine forall_congr' fun a => ?_
  have vertices : ((toSimpleGraph X).connectedComponentMk a).supp = {b | (toSimpleGraph X).Reachable a b} :=
    Set.ext fun _ => eq_comm.trans ConnectedComponent.eq
  rw [ZMod.natCast_eq_natCast_iff', Nat.even_iff, vertices, count]
  omega

/-- The edges of a perfect matching add up to the all-ones vector. -/
theorem HasPerfectMatching.spansOnes [Fintype V] [DecidableEq V] (h : HasPerfectMatching X) : SpansOnes F X := by
  obtain ⟨σ, edge⟩ := hasPerfectMatching_iff.1 h
  have total : ∑ u, edgeVector F (u, σ u) = 1 := by
    rw [← univ_sum_single (1 : V ⊕ V → F), Fintype.sum_sum_type, sum_add_distrib]
    exact congrArg _ (Fintype.sum_equiv σ _ _ fun _ => rfl)
  rw [SpansOnes, ← total]
  exact sum_mem fun u _ => Submodule.subset_span ⟨_, edge u, rfl⟩

/-- A circuit for this function satisfies the hypothesis of Theorem 4.1(a). -/
theorem MonotoneCircuit.DecidesWithin.separates_of_spansOnes [Fintype V] [DecidableEq V] {C : MonotoneCircuit (V × V)}
    {Γ : BipartiteGraph V} (h : C.DecidesWithin Γ (SpansOnes F)) : C.Separates Γ := by
  refine ⟨fun M inside perfect => (h M inside).2 perfect.hasPerfectMatching.spansOnes,
    fun X inside ⟨L, R, closed, surplus⟩ accepts => ?_⟩
  simpa [surplus] using ((h X inside).1 accepts).balanced closed

end MonotoneMatching
