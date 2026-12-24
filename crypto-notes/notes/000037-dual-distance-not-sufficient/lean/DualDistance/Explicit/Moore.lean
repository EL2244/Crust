import Shared.Algebra.Graphs.Walks

/-!
# The Moore bound with two degrees

Near any one vertex, a graph without short cycles looks like a tree. So the layers at distance 0, 1, 2, … from that
vertex grow as fast as the degrees allow. The paper counts the walks that never turn back, which comes to the same
thing.
-/

namespace DualDistance
open Finset SimpleGraph
variable {V : Type} {G : SimpleGraph V} {root v w w' : V} {s t : Finset V} {i j k l : ℕ}

/-- Near the root, a vertex has at most one neighbor that is no farther away, since two would close a short cycle. -/
theorem eq_of_adj_of_edist_le (girth : (2 * (i + 1) : ℕ) < G.egirth) (far : i ≤ G.edist v root) (adj : G.Adj v w)
    (near : G.edist w root ≤ i) (adj' : G.Adj v w') (near' : G.edist w' root ≤ i) : w = w' := by
  classical
  have path {w : V} (adj : G.Adj v w) (near : G.edist w root ≤ i) :
      ∃ p : G.Walk v root, p.IsPath ∧ p.length ≤ i + 1 ∧ p.snd = w := by
    obtain ⟨p, short⟩ := SimpleGraph.edist_le_iff.1 near
    have short := p.length_bypass_le_length.trans short
    refine ⟨.cons adj p.bypass, p.bypass_isPath.cons fun mem => ?_, Nat.succ_le_succ short, by simp⟩
    exact ((Walk.length_dropUntil_lt_length mem adj.ne).trans_le short).not_ge (Nat.cast_le.1 (far.trans (edist_le _)))
  obtain ⟨p, hp, short, rfl⟩ := path adj near
  obtain ⟨p', hp', short', rfl⟩ := path adj' near'
  by_contra ne
  obtain ⟨_, -, -, c, cycle, le⟩ := hp.exists_isCycle_length_le_add_of_ne hp' (ne_of_apply_ne Walk.snd ne)
  exact girth.not_ge ((egirth_le_length cycle).trans (Nat.cast_le.2 (by omega)))

variable [DecidableRel G.Adj]

/-- If every vertex of `s` has more than `k` neighbors in `t`, then each layer of `t` is at least `k` times as large as
the layer of `s` before it. -/
theorem card_layer_mul_le (girth : (2 * (i + 1) : ℕ) < G.egirth) (degree : ∀ v ∈ s, k < #{w ∈ t | G.Adj v w}) :
    #{v ∈ s | G.edist v root = i} * k ≤ #{w ∈ t | G.edist w root = (i + 1 : ℕ)} := by
  refine (card_mul_le_card_mul G.Adj (n := 1) (fun v hv => ?_) fun w hw => ?_).trans_eq (mul_one _)
  · obtain ⟨hv, layer⟩ := mem_filter.1 hv
    have back : #{w ∈ t.filter (G.Adj v) | G.edist w root ≤ i} ≤ 1 := card_le_one.2 fun w hw w' hw' => by
      simp only [mem_filter] at hw hw'
      exact eq_of_adj_of_edist_le girth layer.ge hw.1.2 hw.2 hw'.1.2 hw'.2
    have split := card_filter_add_card_filter_not (s := t.filter (G.Adj v)) (G.edist · root ≤ i)
    have many : k < #(t.filter (G.Adj v)) := degree v hv
    refine (show k ≤ #{w ∈ t.filter (G.Adj v) | ¬ G.edist w root ≤ i} by omega).trans (card_le_card fun w hw => ?_)
    simp only [mem_bipartiteAbove, mem_filter, not_le] at hw ⊢
    refine ⟨⟨hw.1.1, le_antisymm ?_ (Order.add_one_le_of_lt hw.2)⟩, hw.1.2⟩
    simpa [layer, edist_eq_one_iff_adj.2 hw.1.2.symm, add_comm] using G.edist_triangle (u := w) (v := v) (w := root)
  · refine card_le_one.2 fun v hv v' hv' => ?_
    simp only [mem_bipartiteBelow, mem_filter] at hw hv hv'
    exact eq_of_adj_of_edist_le girth (by simp [hw.2]) hv.2.symm hv.1.2.le hv'.2.symm hv'.1.2.le

/-- **The Moore bound.** If a walk always has `k` ways to go on from `s` to `t`, and `l` ways to go on from `t` to `s`,
then it branches like a tree. -/
theorem pow_lt_card_of_lt_egirth (girth : (4 * j : ℕ) < G.egirth) (hj : j ≠ 0) (nonempty : s.Nonempty)
    (hk : ∀ v ∈ s, k < #{w ∈ t | G.Adj v w}) (hl : ∀ w ∈ t, l < #{v ∈ s | G.Adj w v}) : (k * l) ^ j < #s := by
  obtain ⟨root, mem⟩ := nonempty
  have short {n : ℕ} (h : n ≤ 4 * j) : n < G.egirth := (Nat.cast_le.2 h).trans_lt girth
  have layer (i : ℕ) (hi : i ≤ j) : (k * l) ^ i ≤ #{v ∈ s | G.edist v root = (2 * i : ℕ)} := by
    induction i with
    | zero => exact card_pos.2 ⟨root, by simpa⟩
    | succ i ih =>
      grw [pow_succ, ← mul_assoc, ih (by omega), card_layer_mul_le (short (by omega)) hk]
      exact card_layer_mul_le (short (by omega)) hl
  exact (layer j le_rfl).trans_lt (card_lt_card (filter_ssubset.2 ⟨root, mem, by simpa⟩))

end DualDistance
