import CircularFlows.Trees.Incidence

/-! # The theorem of Nash-Williams and Tutte, and its fractional form -/

namespace CircularFlows
open CircularFlows Finset

variable {V E : Type} [Fintype E] {G : Multigraph V E}

/-- A connected spanning subgraph has at least `k - 1` edges between `k` parts. -/
theorem le_card_crossing_of_connected {T : Set E} [DecidablePred (· ∈ T)] (h : (G.restrict T).IsConnected) {k : ℕ}
    {P : V → Fin k} (onto : P.Surjective) : k ≤ #{e ∈ G.crossing P | e ∈ T} + 1 := by
  let F : Finset E := {e ∈ G.crossing P | e ∈ T}
  let H : Multigraph (Fin k) F := ⟨fun e => P (G.tail e), fun e => P (G.head e)⟩
  have step (e : T) : H.toSimpleGraph.Reachable (P (G.tail e)) (P (G.head e)) := by
    by_cases same : P (G.tail e) = P (G.head e)
    · rw [same]
    · exact H.reachable_tail_head ⟨e, mem_filter.2 ⟨G.mem_crossing.2 same, e.2⟩⟩
  have : Nonempty (Fin k) := h.nonempty.map P
  have connected : H.toSimpleGraph.Connected := ⟨onto.forall₂.2 fun u v =>
    ((G.restrict T).apply_eq_of_reachable (f := fun w => H.toSimpleGraph.Reachable (P u) (P w))
      (fun e => propext ⟨(·.trans (step e)), (·.trans (step e).symm)⟩) (h.preconnected u v)).mp ⟨.nil⟩⟩
  simpa only [SimpleGraph.connected_iff_card_connectedComponent.1 connected, Fintype.card_fin, Fintype.card_coe]
    using H.card_le_card_add

namespace Multigraph
variable [Fintype V] [Nontrivial V]

/-- No packing exceeds the strength, since each of its trees has at least `k - 1` edges between `k` parts. -/
theorem sum_le_strength {ι : Type} [Fintype ι] {T : ι → Set E} [∀ i, DecidablePred (· ∈ T i)] {x : ι → ℝ}
    (tree : ∀ i, G.IsSpanningTree (T i)) (nonneg : ∀ i, 0 ≤ x i) (load : ∀ e, ∑ i with e ∈ T i, x i ≤ 1) :
    ∑ i, x i ≤ G.strength :=
  G.le_strength fun k _ P onto => calc
    (∑ i, x i) * (k - 1) = ∑ i, x i * (k - 1) := sum_mul ..
    _ ≤ ∑ i, x i * #{e ∈ G.crossing P | e ∈ T i} := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.2 (by exact_mod_cast le_card_crossing_of_connected (tree i).1 onto)) (nonneg i)
    _ = ∑ e ∈ G.crossing P, ∑ i with e ∈ T i, x i := by
      simp only [card_filter, Nat.cast_sum, mul_sum, sum_filter]
      rw [sum_comm]
      simp
    _ ≤ #(G.crossing P) := by simpa using sum_le_sum (s := G.crossing P) fun e _ => load e

variable (G) in
/-- If each edge may be used `q` times, there is room for q τ spanning trees. This is base packing for the edges of a graph. -/
theorem exists_spanningTrees [DecidableEq E] {m q : ℕ} (strong : m ≤ G.strength * q) :
    ∃ T : Fin m → Finset E, (∀ i, G.IsSpanningTree (T i)) ∧ ∀ e, #{i | e ∈ T i} ≤ q := by
  classical
  obtain rfl | pos := m.eq_zero_or_pos
  · exact ⟨Fin.elim0, by simp, by simp⟩
  have pos : 0 < G.strength := pos_of_mul_pos_left ((Nat.cast_pos.2 pos).trans_le strong) q.cast_nonneg
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  have ranks := (G.partitionInequalities_inv_strength pos).rankInequalities v₀ fun _ => by positivity
  simpa only [isBasis_incidence_iff] using ranks.exists_bases m (fun _ => q) fun _ => by rwa [mul_one_div, div_le_iff₀' pos]

end Multigraph

theorem tree_packing : TreePacking := by
  classical
  intro V E _ _ _ G m
  refine ⟨fun ⟨T, tree, disjoint⟩ => ?_, fun strong => ?_⟩
  · have once (e) : #{i | e ∈ T i} ≤ 1 := card_le_one.2 fun i hi j hj =>
      disjoint.eq (Set.not_disjoint_iff.2 ⟨e, (mem_filter.1 hi).2, (mem_filter.1 hj).2⟩)
    simpa using Multigraph.sum_le_strength tree (fun _ => zero_le_one) (by simpa using once)
  · obtain ⟨T, tree, once⟩ := G.exists_spanningTrees (m := m) (q := 1) (by simpa)
    exact ⟨fun i => T i, tree, fun i j ne =>
      Set.disjoint_left.2 fun e hi hj => ne (card_le_one.1 (once e) i (by simpa using hi) j (by simpa using hj))⟩

/-- The strength is a fraction m / q, so `m` trees of weight 1/q attain it. -/
theorem fractional_tree_packing : FractionalTreePacking := by
  classical
  intro V E _ _ _ G
  refine ⟨?_, fun t ⟨n, T, x, tree, nonneg, total, load⟩ => total ▸ Multigraph.sum_le_strength tree nonneg load⟩
  obtain ⟨k, two, P, -, eq⟩ := G.exists_strength_mul_eq
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
  rw [Nat.cast_succ, add_sub_cancel_right] at eq
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  obtain ⟨T, tree, few⟩ := G.exists_spanningTrees eq.ge
  refine ⟨_, fun i => T i, fun _ => (q : ℝ)⁻¹, tree, fun _ => by positivity, by simp [← eq, pos.ne'], fun e => ?_⟩
  simpa [mul_inv_le_iff₀ pos] using few e

end CircularFlows
