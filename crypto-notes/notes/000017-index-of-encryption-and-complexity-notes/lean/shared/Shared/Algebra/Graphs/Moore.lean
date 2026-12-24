import Shared.Algebra.Graphs.Cycles

/-! # A weak form of the Moore bound

A graph with `c` times as many edges as vertices and no cycle of length at most `2m` has at least `c ^ m` vertices.
At average degree `d` the base is thus `d / 2`. The full Moore bound, which Alon, Hoory and Linial extended to irregular
graphs, has the base `d - 1` and is not proved here.

In a smallest subgraph of that density, every set `B` of vertices touches at least `c |B|` edges. If `B` is a small ball, these
edges belong to a spanning tree of the next ball, which is therefore `c` times as large. -/

open Finset

/-- A weak Moore bound: at average degree `d` its base is `d / 2`, where the full bound has `d - 1`. -/
theorem SimpleGraph.moore_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [Fintype G.edgeSet] {c : ℝ} {m : ℕ}
    (hc : 0 ≤ c) (dense : c * Fintype.card V ≤ #G.edgeFinset) (girth : (2 * m : ℕ) < G.egirth) :
    c ^ m ≤ Fintype.card V := by
  classical
  obtain ⟨within, mem⟩ : ∃ within : Finset V → Finset (Sym2 V), ∀ S a b, s(a, b) ∈ within S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S :=
    ⟨fun S => {z ∈ G.edgeFinset | ∀ v ∈ z, v ∈ S}, by simp⟩
  obtain ⟨S, hS, least⟩ := exists_min_image {S : Finset V | S.Nonempty ∧ c * #S ≤ #(within S)} card
    ⟨univ, mem_filter.2 ⟨mem_univ _, univ_nonempty, by rwa [show within univ = G.edgeFinset by ext z; induction z; simp [mem]]⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hS least
  obtain ⟨⟨root, hroot⟩, hS⟩ := hS
  -- The ball `B` of radius `r` is reached from the root along the edges `T` alone.
  have ball (r) (hr : r ≤ m) : ∃ (B : Finset V) (T : Finset (Sym2 V)), B ⊆ S ∧ #T < #B ∧ c ^ r ≤ #B ∧
      ∀ v ∈ B, ∀ z ∉ T, ∃ p : (G.deleteEdges {z}).Walk v root, p.length ≤ r := by
    induction r with
    | zero => exact ⟨{root}, ∅, by simpa, by simp, by simp, fun v hv z _ => by rw [mem_singleton.1 hv]; exact ⟨.nil, le_rfl⟩⟩
    | succ r ih =>
      obtain ⟨B, T, hB, hT, big, walk⟩ := ih (by omega)
      obtain ⟨N, hN⟩ : ∃ N : Finset V, ∀ v, v ∈ N ↔ v ∈ S ∧ v ∉ B ∧ ∃ w ∈ B, G.Adj v w :=
        ⟨{v ∈ S | v ∉ B ∧ ∃ w ∈ B, G.Adj v w}, fun _ => mem_filter⟩
      choose! parent hp adj using fun v hv => ((hN v).1 hv).2.2
      let T' := T ∪ N.image fun v => s(v, parent v)
      have count : #T' < #(B ∪ N) := by
        rw [card_union_of_disjoint (s := B) (disjoint_right.2 fun v hv => ((hN v).1 hv).2.1)]
        exact (card_union_le _ _).trans_lt (Nat.add_lt_add_of_lt_of_le hT card_image_le)
      have walk' (v) (hv : v ∈ B ∪ N) (z) (hz : z ∉ T') : ∃ p : (G.deleteEdges {z}).Walk v root, p.length ≤ r + 1 := by
        obtain hv | hv := mem_union.1 hv
        · exact (walk v hv z fun h => hz (mem_union_left _ h)).imp fun _ => Nat.le_succ_of_le
        · obtain ⟨p, hl⟩ := walk _ (hp v hv) z fun h => hz (mem_union_left _ h)
          exact ⟨.cons (deleteEdges_adj.2 ⟨adj v hv, fun e => hz (mem_union_right _ (mem_image.2 ⟨v, hv, e⟩))⟩) p,
            Nat.succ_le_succ hl⟩
      have touch {a b} (e : G.Adj a b) (ha : a ∈ B) (hb : b ∈ S) : s(a, b) ∈ T' := by_contra fun hz => by
        obtain ⟨p, hp⟩ := walk a ha _ fun h => hz (mem_union_left _ h)
        obtain ⟨q, hq⟩ := walk' b (mem_union.2 ((em _).imp_right fun h => (hN b).2 ⟨hb, h, a, ha, e.symm⟩)) _ hz
        obtain ⟨w, cycle, short⟩ := exists_isCycle_of_walk_deleteEdge e (p.append q.reverse)
        have : 2 * m < w.length := Nat.cast_lt.1 (girth.trans_le (egirth_le_length cycle))
        rw [Walk.length_append, Walk.length_reverse] at short
        omega
      have split : within S ⊆ within (S \ B) ∪ T' := fun z => by
        induction z with | h a b => ?_
        simp only [mem_union, mem, mem_sdiff]
        rintro ⟨e, ha, hb⟩
        by_cases h₁ : a ∈ B; · exact .inr (touch e h₁ hb)
        by_cases h₂ : b ∈ B; · exact .inr (Sym2.eq_swap ▸ touch e.symm h₂ ha)
        exact .inl ⟨e, ⟨ha, h₁⟩, hb, h₂⟩
      have size := card_sdiff_add_card_eq_card hB
      have sparse : #(within (S \ B)) ≤ c * #(S \ B) := by
        obtain e | ne := (S \ B).eq_empty_or_nonempty
        · simp [e, show within ∅ = ∅ by ext z; induction z; simp [mem]]
        · exact le_of_not_gt fun h => by have := least _ ⟨ne, h.le⟩; omega
      refine ⟨B ∪ N, T', union_subset hB fun v hv => ((hN v).1 hv).1, count, ?_, walk'⟩
      have : (#(within S) : ℝ) ≤ #(within (S \ B)) + #(B ∪ N) := by
        exact_mod_cast ((card_le_card split).trans (card_union_le _ _)).trans (Nat.add_le_add_left count.le _)
      rw [← size, Nat.cast_add] at hS
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right big hc]
  obtain ⟨B, -, -, -, h, -⟩ := ball m le_rfl
  exact h.trans (by exact_mod_cast card_le_univ B)

/-- The same weak Moore bound, with base half the average degree, for multigraphs. -/
theorem Multigraph.moore_bound {V E : Type*} [Fintype V] [Nonempty V] [Fintype E] (G : Multigraph V E) {c : ℝ} {m : ℕ}
    (hc : 0 ≤ c) (dense : c * Fintype.card V ≤ Fintype.card E) (girth : ∀ k ≤ 2 * m, ¬G.HasCycleOfLength k) :
    c ^ m ≤ Fintype.card V := by
  classical
  obtain rfl | hm := m.eq_zero_or_pos
  · rw [pow_zero]; exact_mod_cast Fintype.card_pos
  have := isSimple_iff_card_le.1 (isSimple_iff.2 ⟨girth 1 (by omega), girth 2 (by omega)⟩)
  refine G.toSimpleGraph.moore_bound hc (dense.trans (by exact_mod_cast this)) ?_
  refine (Nat.cast_lt.2 (Nat.lt_succ_self _)).trans_le (SimpleGraph.le_egirth.2 fun v p h => Nat.cast_le.2 ?_)
  exact Nat.lt_of_not_le fun le => girth _ le ((hasCycleOfLength_iff h.three_le_length).2 ⟨v, p, h, rfl⟩)
