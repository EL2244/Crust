import Shared.Algebra.Graphs.Defs

/-! # Matchings, cuts, sums over edges and greedy coloring -/

open Finset

namespace SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem IsIndepSet.subset {s t : Set V} (h : t ⊆ s) (hs : G.IsIndepSet s) : G.IsIndepSet t := Set.Pairwise.mono h hs

theorem colorable_iff_exists_fun {n : ℕ} : G.Colorable n ↔ ∃ c : V → Fin n, ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w :=
  ⟨fun ⟨c⟩ => ⟨c, fun _ _ h => c.valid h⟩, fun ⟨c, h⟩ => ⟨.mk c fun a => h a⟩⟩

/-- A matching is a set of edges, no two of which share a vertex. -/
theorem isMatching_iff {M : Set (Sym2 V)} :
    G.IsMatching M ↔ M ⊆ G.edgeSet ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v ∈ e, v ∈ f → e = f := by
  constructor
  · rintro ⟨H, h, rfl⟩
    refine ⟨H.edgeSet_subset, fun e he f hf v hve hvf => ?_⟩
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hve
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hvf
    rw [Subgraph.mem_edgeSet] at he hf
    rw [(h (H.edge_vert he)).unique he hf]
  · rintro ⟨sub, h⟩
    refine ⟨⟨{v | ∃ w, s(v, w) ∈ M}, fun v w => s(v, w) ∈ M, fun a => sub a, fun a => ⟨_, a⟩,
      ⟨fun _ _ a => Sym2.eq_swap ▸ a⟩⟩, ?_, Set.ext (Sym2.ind fun _ _ => Iff.rfl)⟩
    rintro v ⟨w, hw⟩
    exact ⟨w, hw, fun x hx => Sym2.congr_right.1 (h _ hx _ hw v (by simp) (by simp))⟩

/-- A perfect matching is a matching that covers every vertex. -/
theorem isPerfectMatching_iff {M : Set (Sym2 V)} : G.IsPerfectMatching M ↔ G.IsMatching M ∧ ∀ v, ∃ e ∈ M, v ∈ e := by
  constructor
  · rintro ⟨H, h, rfl⟩
    exact ⟨⟨H, h.1, rfl⟩, fun v => let ⟨w, hw, _⟩ := h.1 (h.2 v); ⟨s(v, w), hw, by simp⟩⟩
  · rintro ⟨⟨H, h, rfl⟩, covers⟩
    refine ⟨H, ⟨h, fun v => ?_⟩, rfl⟩
    obtain ⟨e, he, hv⟩ := covers v
    exact H.mem_verts_of_mem_edge he hv

variable (G)

theorem card_interedges [DecidableRel G.Adj] (S T : Finset V) :
    #(G.interedges S T) = ∑ v ∈ S, ∑ w ∈ T, if G.Adj v w then 1 else 0 := by
  rw [interedges_def, card_filter, sum_product]

theorem card_interedges_comm [DecidableRel G.Adj] (S T : Finset V) : #(G.interedges S T) = #(G.interedges T S) :=
  have := G.symm
  Rel.card_interedges_comm S T

variable [Fintype V]

theorem cutSize_eq_card_interedges [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    G.cutSize S = #(G.interedges S Sᶜ) := by
  unfold cutSize; congr!

theorem cutSize_eq_sum [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    G.cutSize S = ∑ v ∈ S, ∑ w ∈ Sᶜ, if G.Adj v w then 1 else 0 := by
  rw [cutSize_eq_card_interedges, card_interedges]

@[simp] theorem cutSize_compl [DecidableEq V] (S : Finset V) : G.cutSize Sᶜ = G.cutSize S := by
  classical
  rw [cutSize_eq_card_interedges, cutSize_eq_card_interedges, compl_compl, card_interedges_comm]

variable [G.LocallyFinite]

omit [Fintype V] in
/-- The edges at a vertex correspond to its neighbors. -/
theorem sum_edgeFinset_filter_mem [DecidableEq V] [Fintype G.edgeSet] {M : Type*} [AddCommMonoid M] (v : V)
    (f : Sym2 V → M) : ∑ e ∈ G.edgeFinset with v ∈ e, f e = ∑ w ∈ G.neighborFinset v, f s(v, w) := by
  refine (sum_bij (fun w _ => s(v, w)) (by simp) (fun _ _ _ _ => Sym2.congr_right.1) (fun e he => ?_) (by simp)).symm
  obtain ⟨he, w, rfl⟩ := mem_filter.1 he
  exact ⟨w, by simpa using he, rfl⟩

omit [Fintype V] in
theorem card_edgeFinset_filter_mem [DecidableEq V] [Fintype G.edgeSet] (v : V) :
    #{e ∈ G.edgeFinset | v ∈ e} = G.degree v := by
  rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]

/-- A sum over ordered pairs of adjacent vertices meets every edge twice. -/
theorem sum_sum_neighborFinset [Fintype G.edgeSet] {M : Type*} [AddCommMonoid M] (f : Sym2 V → M) :
    ∑ v, ∑ w ∈ G.neighborFinset v, f s(v, w) = 2 • ∑ e ∈ G.edgeFinset, f e := by
  classical
  simp only [← sum_edgeFinset_filter_mem, sum_filter]
  rw [sum_comm, smul_sum]
  refine sum_congr rfl (Sym2.ind fun v w he => ?_)
  rw [← sum_filter, sum_const, ← card_pair (G.ne_of_adj (mem_edgeFinset.1 he))]
  congr 2; ext; simp

/-- Greedy coloring: if every nonempty set has a vertex with at most `d` neighbors in it, then `d + 1` colors suffice. -/
theorem colorable_of_degenerate [DecidableEq V] {d : ℕ}
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #(G.neighborFinset v ∩ S) ≤ d) : G.Colorable (d + 1) := by
  suffices ∀ S : Finset V, ∃ c : V → Fin (d + 1), ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w by
    obtain ⟨c, hc⟩ := this univ
    exact colorable_iff_exists_fun.2 ⟨c, fun v w => hc v (mem_univ _) w (mem_univ _)⟩
  intro S
  induction S using Finset.strongInduction with | H S ih => ?_
  obtain rfl | hS := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain ⟨u, hu, hd⟩ := h S hS
  obtain ⟨c, hc⟩ := ih _ (erase_ssubset hu)
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := (G.neighborFinset u ∩ S).image c) (t := univ)
    (card_image_le.trans_lt (by simpa using hd))
  refine ⟨fun v => if v = u then a else c v, fun v hv w hw hvw => ?_⟩
  have := hvw.symm; have := hvw.ne
  simp only [mem_image, mem_inter, mem_neighborFinset, mem_erase] at ha hc
  grind

theorem colorable_of_degree_le {d : ℕ} (h : ∀ v, G.degree v ≤ d) : G.Colorable (d + 1) := by
  classical
  exact G.colorable_of_degenerate fun _ ⟨v, hv⟩ => ⟨v, hv, (card_le_card inter_subset_left).trans (h v)⟩

end SimpleGraph
