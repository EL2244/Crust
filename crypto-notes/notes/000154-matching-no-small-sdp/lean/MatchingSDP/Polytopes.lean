import MatchingSDP.Matching
import MatchingSDP.Polytopes.Blossoms
import MatchingSDP.Polytopes.Cuts
import MatchingSDP.Polytopes.LineGraph
import MatchingSDP.Polytopes.Tours

/-!
# Other polytopes (Corollary 6.1)

Each reduction loses only a constant factor in the number of vertices, so the bound `2^Ω(n)` passes at full strength
from perfect matchings to tours, and from perfect matchings of degree three to stable sets, correlations and cuts.
-/

namespace MatchingSDP

open Filter

/-- A bound `2^Ω(l)` for the sets `K l` with even `l` gives the bound `2^Ω(n)` for all the sets `K' n`, if a formulation
of `K' n` yields one of `K l` for an `l` that is a constant fraction of `n`. -/
theorem exponential_of_reduction {ι κ : ℕ → Type} {K : ∀ l, Set (ι l → ℝ)} {K' : ∀ n, Set (κ n → ℝ)} {c : ℝ}
    (hc : 0 < c) (hard : ∀ᶠ l : ℕ in atTop, Even l → NeedsSize (K l) (2 ^ (c * l))) (a : ℕ) [NeZero a]
    (reduce : ∀ n r, a ≤ n → HasFormulation (K' n) r → HasFormulation (K (2 * (n / a))) r) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, NeedsSize (K' n) (2 ^ (c * n)) := by
  have ha := NeZero.pos a
  obtain ⟨l₀, hard⟩ := eventually_atTop.1 hard
  refine ⟨c / a, by positivity, (eventually_ge_atTop ((l₀ + 1) * a)).mono fun n hn r h => ?_⟩
  have large : l₀ + 1 ≤ n / a := (Nat.le_div_iff_mul_le ha).2 hn
  refine le_trans ?_ (hard _ (by omega) (even_two_mul _) r (reduce n r (le_of_mul_le_of_one_le_right hn l₀.succ_pos) h))
  have fraction : n ≤ a * (2 * (n / a)) := (Nat.lt_mul_div_succ n ha).le.trans (Nat.mul_le_mul_left _ (by omega))
  rw [Real.rpow_le_rpow_left_iff one_lt_two, div_mul_eq_mul_div, div_le_iff₀' (by positivity), mul_left_comm]
  gcongr
  exact_mod_cast fraction

/-- **Corollary 6.1(b).** -/
theorem travelingSalesman_bound : TravelingSalesmanBound := by
  obtain ⟨c, hc, hard⟩ := perfectMatching_bound
  exact exponential_of_reduction hc hard 4 fun n r _ h => h.perfectMatching_of_tours (by omega) (by omega)

/-- **Corollary 6.1(c).** The graphs are the line graphs of the hard graphs of degree three. -/
theorem stableSet_bound : StableSetBound := by
  classical
  obtain ⟨Γ, -, degree, c, hc, hard⟩ := degreeThree_bound
  have name (n : ℕ) : (Γ (2 * (n / 3))).edgeSet ↪ Fin n := Nonempty.some <| by
    have := two_mul_card_edges_le (degree (2 * (n / 3)))
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin] at this ⊢
    omega
  exact ⟨fun n => (Γ _).lineGraph.map (name n), 6,
    fun n v => degree_map_le (fun e => degree_lineGraph_le (degree _) e) _ v,
    exponential_of_reduction hc hard 3 fun n r _ h => h.perfectMatching_of_stableSets⟩

/-- **Corollary 6.1(d)**, for the correlation polytope. -/
theorem correlation_bound : CorrelationBound := by
  obtain ⟨G, -, -, c, hc, hard⟩ := stableSet_bound
  exact ⟨c, hc, hard.mono fun n hn r h => hn r (h.stableSet_of_correlations (G n))⟩

/-- **Corollary 6.1(d)**, for the cut polytope. -/
theorem cut_bound : CutBound := by
  obtain ⟨c, hc, hard⟩ := correlation_bound
  exact exponential_of_reduction hc (hard.mono fun _ h _ => h) 3 fun n r _ h => h.correlation_of_cuts (by omega)

/-- **Corollary 6.1(e).** The hard graph on about `min(n, 1/ε) / 2` vertices is placed inside `Kₙ`. -/
theorem approximateMatching_bound : ApproximateMatchingBound := by
  obtain ⟨Γ, -, -, c, hc, hard⟩ := oddSet_bound
  obtain ⟨l₀, hard⟩ := eventually_atTop.1 hard
  refine ⟨c / 4, by positivity, max (2 * l₀ + 4) (8 + 8 / c), fun n ε hε large K lower upper => ?_⟩
  obtain ⟨le_n, le_inv⟩ := le_min_iff.1 (le_refl (min (n : ℝ) (1 / ε)))
  have ht : 0 ≤ min (n : ℝ) (1 / ε) := by positivity
  generalize min (n : ℝ) (1 / ε) = t at *
  rw [max_le_iff, ← le_sub_iff_add_le' (a := 8), div_le_iff₀ hc] at large
  obtain ⟨l, even, above, below⟩ : ∃ l : ℕ, Even l ∧ t / 2 - 2 ≤ l ∧ l ≤ t / 2 := by
    refine ⟨2 * ⌊t / 4⌋₊, even_two_mul _, ?_, ?_⟩ <;> push_cast
    · linarith [Nat.lt_floor_add_one (t / 4)]
    · linarith [Nat.floor_le (show 0 ≤ t / 4 by positivity)]
  have fits : l ≤ n := Nat.cast_le.1 (by linarith : (l : ℝ) ≤ n)
  have small : ε * Fintype.card (Fin l) ≤ 1 / 2 := by
    rw [Fintype.card_fin]
    linarith [(le_div_iff₀ hε).1 le_inv, mul_le_mul_of_nonneg_left below hε.le]
  have rank := (hard l (Nat.cast_le.1 (by linarith : (l₀ : ℝ) ≤ l)) even (1 / 2) (by norm_num) (by norm_num)).1
  refine (rank.needsSize_of_approximation (Fin.castLEEmb fits) hε.le small lower upper).mono ?_
  have gain : (2 : ℝ) ^ (c / 4 * t + 1 + 1) ≤ 2 ^ (c * l) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left above hc.le])
  rw [Real.rpow_add_one two_ne_zero, Real.rpow_add_one two_ne_zero] at gain
  linarith [Real.one_le_rpow one_le_two (show 0 ≤ c / 4 * t by positivity)]

end MatchingSDP
