import CircularFlows.Sharpness.EdgeTransitive
import CircularFlows.Sharpness.Valuations

/-! # Complete graphs -/

namespace CircularFlows.Complete
open CircularFlows Finset

variable {n m : ℕ}

theorem isSimple : (completeGraph n).IsSimple := by
  refine ⟨fun e => e.2.ne, fun ⟨⟨a, b⟩, lt⟩ ⟨⟨c, d⟩, lt'⟩ same => ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : a = c ∧ b = d ∨ a = d ∧ b = c := Sym2.eq_iff.1 same
  exacts [rfl, absurd lt lt'.not_gt]

theorem exists_edge {u v : Fin n} (ne : u ≠ v) : ∃ e, (completeGraph n).ends e = s(u, v) :=
  ne.lt_or_gt.elim (fun lt => ⟨⟨(u, v), lt⟩, rfl⟩) fun lt => ⟨⟨(v, u), lt⟩, Sym2.eq_swap⟩

/-- Our complete graph is Mathlib's, with a direction on each edge. -/
theorem toSimpleGraph_eq : (completeGraph n).toSimpleGraph = SimpleGraph.completeGraph (Fin n) :=
  top_unique fun _ _ ne => ⟨exists_edge ne, ne⟩

theorem isEdgeTransitive : (completeGraph n).IsEdgeTransitive := fun a₀ => by
  refine Multigraph.isEdgeTransitive_of_injective isSimple.2 a₀ (fun a => ?_) a₀
  obtain ⟨σ, first, second⟩ :=
    MulAction.is_two_pretransitive_iff.1 (Equiv.Perm.isMultiplyPretransitive (Fin n) 2) a₀.2.ne a.2.ne
  exact ⟨σ, Sym2.eq_iff.2 (.inl ⟨first.symm, second.symm⟩), fun e => exists_edge (σ.injective.ne e.2.ne)⟩

/-- An ordered pair of vertices is an edge, an edge reversed, or a vertex taken twice. -/
theorem sum_edges (F : Fin n → Fin n → ℕ) :
    ∑ e, (F ((completeGraph n).tail e) ((completeGraph n).head e) + F ((completeGraph n).head e) ((completeGraph n).tail e))
      + ∑ v, F v v = ∑ u, ∑ v, F u v := by
  have edges (F : Fin n → Fin n → ℕ) : ∑ e, F ((completeGraph n).tail e) ((completeGraph n).head e) =
      ∑ u, ∑ v, if u < v then F u v else 0 := by
    rw [← Fintype.sum_prod_type', ← sum_filter]
    exact (sum_subtype _ (by simp) fun p : Fin n × Fin n => F p.1 p.2).symm
  have diagonal : ∑ v, F v v = ∑ u, ∑ v, if u = v then F u v else 0 := by simp
  rw [sum_add_distrib, edges F, (edges fun u v => F v u).trans sum_comm, diagonal]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> omega

theorem card_cut (S : Finset (Fin n)) : #((completeGraph n).cut S) = #S * (n - #S) := by
  have pairs := sum_edges fun u v => (if u ∈ S then 1 else 0) * if v ∈ Sᶜ then 1 else 0
  rw [← sum_mul_sum, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, ← card_eq_sum_ones, ← card_eq_sum_ones, card_compl,
    Fintype.card_fin, sum_eq_zero (s := (univ : Finset (Fin n))) fun v _ => by by_cases h : v ∈ S <;> simp [h]] at pairs
  rw [← pairs, Multigraph.card_cut, add_zero]
  exact sum_congr rfl fun e _ => by simp only [mem_compl]; grind

theorem isEdgeConnected : (completeGraph n).IsEdgeConnected (n - 1) := by
  intro S u hu v hv
  have inside : 0 < #S := card_pos.2 ⟨u, hu⟩
  have outside : 0 < #Sᶜ := card_pos.2 ⟨v, mem_compl.2 hv⟩
  rw [card_compl, Fintype.card_fin] at outside
  obtain ⟨a, b, ha, hb⟩ : ∃ a b, #S = a + 1 ∧ n - #S = b + 1 := ⟨#S - 1, n - #S - 1, by omega, by omega⟩
  rw [card_cut, hb, ha, add_mul, mul_add]
  omega

theorem strength_eq (two : 2 ≤ n) : (completeGraph n).strength = n / 2 := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.1 (by rwa [Fintype.card_fin])
  have connected : (completeGraph n).toSimpleGraph.Connected := toSimpleGraph_eq ▸ SimpleGraph.connected_top
  rw [strength_of_edge_transitive _ _ _ connected isEdgeTransitive, Fintype.card_subtype, Fintype.card_product_filter_lt,
    Fintype.card_fin, Nat.cast_choose_two, div_eq_iff (sub_pos.2 (Nat.one_lt_cast.2 two)).ne']
  ring

theorem le_of_hasCircularFlow (two : 2 ≤ m) {r : ℝ} (flow : (completeGraph (2 * m)).HasCircularFlow r) :
    2 * m / (m - 1) ≤ r := by
  obtain ⟨β, odd, bound⟩ := flow.exists_valuation fun v => by rw [card_cut, card_singleton, Nat.odd_iff]; omega
  -- Some `m` of the odd numbers β have the same sign.
  obtain ⟨S, size, large⟩ :=
    exists_half_large (y := β) (Fintype.card_fin (2 * m)) (fun v zero => by simpa [zero] using odd v) fun _ => one_dvd _
  -- Their cut has m² edges, so r m ≤ (r - 2) m².
  have cut := bound S
  rw [card_cut, size, show 2 * m - m = m by omega, Nat.cast_mul] at cut
  have large : (m : ℝ) ≤ |∑ v ∈ S, (β v : ℝ)| := by rw [mul_one] at large; exact_mod_cast large
  have two : (2 : ℝ) ≤ m := by exact_mod_cast two
  have scaled := (mul_le_mul_of_nonneg_left large (by linarith [flow.1])).trans cut
  rw [div_le_iff₀ (by linarith)]
  exact le_of_mul_le_mul_left (a := (m : ℝ)) (by linarith) (by linarith)

end CircularFlows.Complete
