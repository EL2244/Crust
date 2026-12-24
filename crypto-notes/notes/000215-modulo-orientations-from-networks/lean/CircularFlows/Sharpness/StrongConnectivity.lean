import CircularFlows.Graphs.Orientations
import CircularFlows.Graphs.Strength

/-! # Strongly connected orientations with all out-degrees modulo `m` need τ > m -/

namespace CircularFlows.Multigraph
open CircularFlows Finset

variable {V E : Type} {G D : Multigraph V E} {S : Finset V} {u v : V}

theorem IsStronglyConnected.edge_leaves (strong : D.IsStronglyConnected) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e, D.tail e ∈ S ∧ D.head e ∉ S := by
  by_contra! closed
  refine hv ?_
  clear hv
  induction strong u v with
  | refl => exact hu
  | tail _ step inside =>
    obtain ⟨e, rfl, rfl⟩ := step
    exact closed e inside

variable [Fintype E]

/-- The out-degrees in `S` count the edges within `S`, and at least one more. -/
theorem IsStronglyConnected.card_edgesWithin_lt (strong : D.IsStronglyConnected) (orients : D.IsOrientationOf G)
    (hu : u ∈ S) (hv : v ∉ S) : (#(G.edgesWithin S) : ℤ) < ∑ w ∈ S, (D.outDegree w : ℤ) := by
  classical
  obtain ⟨a, leaves⟩ := strong.edge_leaves hu hv
  rw [sum_outDegree, G.card_edgesWithin, Nat.cast_sum]
  refine sum_lt_sum (fun e _ => ?_) ⟨a, mem_univ a, ?_⟩
  · have := Sym2.eq_iff.1 (orients e); grind
  · have := Sym2.eq_iff.1 (orients a); grind

variable (G) in
/-- Every edge runs between two parts or lies within one. -/
theorem card_crossing_add_sum_edgesWithin [Fintype V] {ι : Type} [Fintype ι] [DecidableEq ι] (P : V → ι) :
    #(G.crossing P) + ∑ i, #(G.edgesWithin {v | P v = i}) = Fintype.card E := by
  classical
  simp only [G.card_edgesWithin, mem_filter, mem_univ, true_and]
  rw [crossing_eq, card_filter, sum_comm, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun e _ => ?_
  simp only [ite_and, sum_ite_eq, mem_univ, ite_true]
  grind

theorem lt_strength_of_stronglyConnected [Fintype V] [Nontrivial V] {m : ℕ}
    (h : ∀ α : V → ℤ, ∑ v, α v ≡ Fintype.card E [ZMOD m] →
      ∃ D : Multigraph V E, D.IsOrientationOf G ∧ D.HasOutDegreesModulo m α ∧ D.IsStronglyConnected) : m < G.strength := by
  classical
  refine G.lt_strength fun k two P onto => ?_
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  choose rep part using onto
  let within (i : Fin (k + 1)) : ℤ := #(G.edgesWithin {v | P v = i})
  have edges : #(G.crossing P) + ∑ i, within i = Fintype.card E := by
    simp only [within]
    exact_mod_cast G.card_crossing_add_sum_edgesWithin P
  -- In every part but the first, ask for a total out-degree equal to the number of edges within it.
  let target (i) := within i + if i = 0 then (#(G.crossing P) : ℤ) else 0
  obtain ⟨α, totals⟩ : ∃ α : V → ℤ, ∀ i, ∑ v with P v = i, α v = target i :=
    ⟨fun v => ∑ i, if rep i = v then target i else 0, fun i => by rw [sum_comm]; simp [part]⟩
  obtain ⟨D, orients, degrees, strong⟩ := h α (by
    rw [← sum_fiberwise univ P, ← edges]
    simp [totals, target, sum_add_distrib, add_comm])
  -- Then the number of edges that leave such a part is a positive multiple of `m`.
  let leaving (i) := ∑ v with P v = i, (D.outDegree v : ℤ) - within i
  have pos (i) : 0 < leaving i := by
    obtain ⟨j, ne⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [Fintype.card_fin]) i
    exact sub_pos.2 (strong.card_edgesWithin_lt orients (u := rep i) (v := rep j) (by simp [part]) (by simpa [part]))
  have dvd (i : Fin k) : (m : ℤ) ∣ leaving i.succ := by
    simpa [sum_sub_distrib, totals, target] using dvd_sum (s := {v | P v = i.succ}) fun v _ => (degrees v).symm.dvd
  have total : ∑ i, leaving i = #(G.crossing P) := by
    rw [sum_sub_distrib, sum_fiberwise, sum_outDegree_univ, ← edges, add_sub_cancel_right]
  have others := sum_le_sum (s := univ) fun i _ => Int.le_of_dvd (pos _) (dvd i)
  rw [Fin.sum_univ_succ] at total
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at others
  have : (m * k : ℤ) < #(G.crossing P) := by linarith [pos 0]
  rw [Nat.cast_succ, add_sub_cancel_right]
  exact_mod_cast this

end CircularFlows.Multigraph
