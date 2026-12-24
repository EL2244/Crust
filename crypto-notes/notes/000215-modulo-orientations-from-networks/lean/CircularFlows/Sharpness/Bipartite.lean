import CircularFlows.Sharpness.EdgeTransitive
import CircularFlows.Graphs.Orientations

/-! # Complete bipartite graphs -/

namespace CircularFlows
open CircularFlows Finset

/-- The complete bipartite graph with parts of sizes `m` and `N`. -/
def completeBipartite (m N : ℕ) : Multigraph (Fin m ⊕ Fin N) (Fin m × Fin N) where
  tail e := .inl e.1
  head e := .inr e.2

namespace CompleteBipartite
variable {m N : ℕ}

theorem isSimple : (completeBipartite m N).IsSimple :=
  ⟨fun _ => Sum.inl_ne_inr, fun _ _ same => by simpa [Multigraph.ends, completeBipartite, Prod.ext_iff] using same⟩

theorem nontrivial (hm : 1 ≤ m) (hN : 1 ≤ N) : Nontrivial (Fin m ⊕ Fin N) := ⟨.inl ⟨0, hm⟩, .inr ⟨0, hN⟩, Sum.inl_ne_inr⟩

theorem isConnected (hm : 1 ≤ m) (hN : 1 ≤ N) : (completeBipartite m N).IsConnected := by
  have edge (i j) := (completeBipartite m N).reachable_tail_head (i, j)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl ⟨0, hm⟩, ?_⟩
  rintro (i | j)
  exacts [(edge ⟨0, hm⟩ ⟨0, hN⟩).trans (edge i ⟨0, hN⟩).symm, edge ⟨0, hm⟩ j]

theorem isEdgeTransitive : (completeBipartite m N).IsEdgeTransitive := fun (i, j) (i', j') =>
  ⟨(Equiv.swap i i').sumCongr (Equiv.swap j j'), (Equiv.swap i i').prodCongr (Equiv.swap j j'), fun _ => rfl, by simp⟩

theorem strength_eq (hm : 1 ≤ m) (hN : 1 ≤ N) : (completeBipartite m N).strength = m * N / (m + N - 1) := by
  have := nontrivial hm hN
  simpa using strength_of_edge_transitive _ _ _ (isConnected hm hN) isEdgeTransitive

/-- The strength tends to `m` as `N` grows. -/
theorem exists_le_strength (hm : 1 ≤ m) {ε : ℝ} (pos : 0 < ε) : ∃ N ≥ 1, m - ε ≤ (completeBipartite m N).strength := by
  obtain ⟨N, large⟩ := exists_nat_gt (m * m / ε)
  have one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨N + 1, N.succ_pos, ?_⟩
  rw [strength_eq hm N.succ_pos, Nat.cast_succ, le_div_iff₀ (by linarith [N.cast_nonneg (α := ℝ)])]
  linarith [(div_lt_iff₀ pos).1 large, mul_nonneg pos.le (m.cast_nonneg (α := ℝ))]

/-- A vertex of the second part whose out-degree is a multiple of `m` is a source or a sink. If they all are, then the
vertices of the first part have equal out-degrees. -/
theorem outDegree_eq_of_dvd {D : Multigraph (Fin m ⊕ Fin N) (Fin m × Fin N)}
    (orients : D.IsOrientationOf (completeBipartite m N)) (dvd : ∀ j, (m : ℤ) ∣ D.outDegree (.inr j)) (i i' : Fin m) :
    (D.outDegree (.inl i) : ℤ) = D.outDegree (.inl i') := by
  obtain ⟨p, _, rfl⟩ : ∃ p, ∃ _ : DecidablePred p, D = (completeBipartite m N).reverse p := ⟨_, _, orients.eq_reverse⟩
  have tail (i j) : ((completeBipartite m N).reverse p).tail (i, j) = if p (i, j) then .inr j else .inl i := rfl
  have first (i) : (((completeBipartite m N).reverse p).outDegree (.inl i) : ℤ) = ∑ j, if p (i, j) then 0 else 1 := by
    rw [Multigraph.outDegree_eq, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun j _ => (Fintype.sum_eq_single i (by grind)).trans (by grind)
  have second (j) : (((completeBipartite m N).reverse p).outDegree (.inr j) : ℤ) = #{i | p (i, j)} := by
    rw [Multigraph.outDegree_eq, Fintype.sum_prod_type, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ => (Fintype.sum_eq_single j (by grind)).trans (by grind)
  have source {i j} (h : p (i, j)) (i') : p (i', j) := by
    have all : m ≤ #{i | p (i, j)} := Nat.le_of_dvd (card_pos.2 ⟨i, by simpa⟩) (by exact_mod_cast second j ▸ dvd j)
    simpa using (eq_of_subset_of_card_le (subset_univ _) ((card_fin m).trans_le all)).ge (mem_univ i')
  rw [first, first]
  exact sum_congr rfl fun j _ => if_congr ⟨(source · i'), (source · i)⟩ rfl rfl

/-- No orientation has the out-degrees 1, -1, 0, 0, … modulo `m`. -/
theorem exists_impossible_outDegrees (three : 3 ≤ m) :
    ∃ α : Fin m ⊕ Fin N → ℤ, ∑ v, α v ≡ Fintype.card (Fin m × Fin N) [ZMOD m] ∧
      ¬∃ D : Multigraph _ _, D.IsOrientationOf (completeBipartite m N) ∧ D.HasOutDegreesModulo m α := by
  refine ⟨fun v => (if v = .inl ⟨0, by omega⟩ then 1 else 0) - if v = .inl ⟨1, by omega⟩ then 1 else 0, ?_, ?_⟩
  · simp [sum_sub_distrib, Int.modEq_iff_dvd]
  · rintro ⟨D, orients, degrees⟩
    have same := outDegree_eq_of_dvd orients (fun j => by simpa using (degrees (.inr j)).symm.dvd) ⟨0, by omega⟩ ⟨2, three⟩
    have one : (m : ℤ) ∣ 1 := by
      simpa using ((same ▸ degrees (.inl ⟨2, three⟩)).symm.trans (degrees (.inl ⟨0, by omega⟩))).dvd
    have := Int.le_of_dvd one_pos one
    omega

end CompleteBipartite
end CircularFlows
