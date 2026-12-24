import Shared.Algebra.Graphs.Walks

/-! # A graph of bounded degree has few connected sets

A connected set of `k + 1` vertices is traced by a closed walk of length `2k`. -/

open Finset

namespace SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v : V}

theorem exists_walk_support_eq {S : Finset V} (hS : (G.induce S).Preconnected) (hv : v ∈ S) :
    ∃ p : G.Walk v v, p.length = 2 * (#S - 1) ∧ p.support.toFinset = S := by
  have grow (j) (hj : j < #S) : ∃ p : G.Walk v v, p.length = 2 * j ∧ p.support.toFinset ⊆ S ∧ #p.support.toFinset = j + 1 := by
    induction j with
    | zero => exact ⟨.nil, by simpa⟩
    | succ j ih =>
      obtain ⟨p, hl, hs, hc⟩ := ih (by omega)
      obtain ⟨w, hw, out⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt hj)
      obtain ⟨⟨a, _⟩, ha, ⟨b, hb⟩, new, e⟩ := (hS ⟨v, hv⟩ ⟨w, hw⟩).exists_boundary_edge (S := {x | x.1 ∈ p.support})
        p.start_mem_support (by simpa using out)
      obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.1 (show a ∈ p.support from ha)
      have e : G.Adj a b := e
      have : (q.append (.cons e (.cons e.symm r))).support.toFinset = insert b (q.append r).support.toFinset := by
        ext x
        have := q.end_mem_support
        have : x ∈ r.support ↔ x = a ∨ x ∈ r.support.tail := by rw [← List.mem_cons, r.cons_tail_support]
        simp only [List.mem_toFinset, mem_insert, Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
          List.mem_cons]
        grind
      exact ⟨q.append (.cons e (.cons e.symm r)), by simp at hl ⊢; omega, this ▸ insert_subset hb hs,
        by rw [this, card_insert_of_notMem (by simpa using new), hc]⟩
  have := card_pos.2 ⟨v, hv⟩
  obtain ⟨p, hl, hs, hc⟩ := grow (#S - 1) (by omega)
  exact ⟨p, hl, eq_of_subset_of_card_le hs (by omega)⟩

/-- With degrees at most `Δ`, at most `Δ ^ (2 (k - 1))` connected sets of `k` vertices contain a given vertex. -/
theorem card_connectedSets_le [G.LocallyFinite] {Δ k : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (𝒮 : Finset (Finset V))
    (h : ∀ S ∈ 𝒮, v ∈ S ∧ #S = k ∧ (G.induce S).Preconnected) : #𝒮 ≤ Δ ^ (2 * (k - 1)) := by
  have traces (n : ℕ) : ∃ T : V → Finset (Finset V), ∀ v, #(T v) ≤ Δ ^ n ∧
      ∀ w (p : G.Walk v w), p.length = n → p.support.toFinset ∈ T v := by
    induction n with
    | zero => exact ⟨fun v => {{v}}, fun v => ⟨by simp, fun w p => by cases p <;> simp⟩⟩
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨fun v => (G.neighborFinset v).biUnion fun w => (T w).image (insert v), fun v => ⟨?_, ?_⟩⟩
      · refine card_biUnion_le.trans ((sum_le_sum fun w _ => card_image_le.trans (hT w).1).trans ?_)
        rw [sum_const, smul_eq_mul, pow_succ']
        exact Nat.mul_le_mul_right _ (hΔ v)
      · rintro w (_ | ⟨e, p⟩) hl
        · simp at hl
        · exact mem_biUnion.2 ⟨_, (G.mem_neighborFinset _ _).2 e, mem_image.2 ⟨_, (hT _).2 _ p (by simpa using hl), by simp⟩⟩
  obtain ⟨T, hT⟩ := traces (2 * (k - 1))
  refine (card_le_card fun S hS => ?_).trans (hT v).1
  obtain ⟨hv, hk, c⟩ := h S hS
  obtain ⟨p, hl, e⟩ := exists_walk_support_eq c hv
  exact e ▸ (hT v).2 v p (hk ▸ hl)

end SimpleGraph
