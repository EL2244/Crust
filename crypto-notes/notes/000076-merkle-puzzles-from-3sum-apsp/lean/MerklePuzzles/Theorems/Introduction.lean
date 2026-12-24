import MerklePuzzles.Theorems.Graphs
import MerklePuzzles.Theorems.Sums
import MerklePuzzles.Weakening

/-! # The claims of Part I -/

namespace MerklePuzzles
open Set

/-- Theorem 12.3 with the published bound on `ω`, for shortest paths alone. -/
theorem from_shortestPaths_of_bound {τ τ' E E' : ℝ} (published : ω ≤ 2.372) (hard : 2.865 ≤ τ) (below : τ < 3)
    (one : 1 ≤ E) (secure : (3 - τ) * (6 - ω) < (3 / 2 - E) * (2 * (τ - ω))) (harder : τ ≤ τ') (weaker : E' ≤ E) :
    GivesKeyExchange id (range shortestPaths) τ' E' ∧ GivesOneWayFunction id (range shortestPaths) τ' E' := by
  have threshold : (18 - 2 * ω) / (7 - ω) < 2.865 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  obtain ⟨exchange, function⟩ := from_shortestPaths τ E (threshold.trans_le hard) below one
    (lt_sub_comm.1 ((div_lt_iff₀ (by linarith)).2 secure))
  exact ⟨exchange.weaken (fun _ => le_rfl) subset_union_right harder weaker,
    function.weaken (fun _ => le_rfl) subset_union_right harder weaker⟩

theorem polynomial_gap : PolynomialGap := by
  refine ⟨fun τ hard => ?_, fun published τ hard => ?_⟩
  · -- It does no harm to assume less than the textbook exponent.
    obtain ⟨τ', above, lt⟩ := exists_between (lt_min hard (by norm_num : (7 / 4 : ℝ) < 2))
    obtain ⟨weaker, below⟩ := lt_min_iff.1 lt
    obtain ⟨exchange, function⟩ :=
      from_threeSum τ' (τ' - 3 / 4) above below (by linarith) ((lt_div_iff₀ (by linarith)).2 (by nlinarith))
    exact ⟨τ' - 3 / 4, by linarith, exchange.weaken (fun _ => le_rfl) Subset.rfl weaker.le le_rfl,
      function.weaken (fun _ => le_rfl) Subset.rfl weaker.le le_rfl⟩
  · exact ⟨1.003, by norm_num,
      from_shortestPaths_of_bound published le_rfl (by norm_num) (by norm_num) (by linarith) hard le_rfl⟩

theorem table_of_exponents : TableOfExponents := by
  refine ⟨fun τ bound entry E lt => ?_, fun published τ bound entry E lt => ?_⟩ <;>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at entry
  · obtain ⟨hard, below, one, secure⟩ : 7 / 4 < τ ∧ τ < 2 ∧ 1 < bound ∧ bound ≤ sumExponent τ := by
      rcases entry with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [sumExponent]
    obtain ⟨exchange, -⟩ := from_threeSum τ (max 1 E) hard below (le_max_left ..) ((max_lt one lt).trans_le secure)
    exact exchange.weaken (fun _ => le_rfl) Subset.rfl le_rfl (le_max_right ..)
  · rcases entry with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact (from_shortestPaths_of_bound published (by norm_num) (by norm_num) (by norm_num) (by linarith) le_rfl
        lt.le).1

theorem gap_from_cliques_and_cuts : GapFromCliquesAndCuts := fun published => by
  have hard : (12 - ω) / (15 - 2 * ω) < 0.939 := (div_lt_iff₀ (by linarith)).2 (by linarith)
  have secure : 1.001 < cliqueExponent 0.939 := lt_sub_comm.1 ((div_lt_iff₀ (by linarith)).2 (by linarith))
  exact ⟨1.001, by norm_num, fun k six thirds => from_cliques k _ _ six thirds hard (by norm_num) (by norm_num) secure,
    (from_cuts _ _ hard (by norm_num) (by norm_num) secure).weaken (fun _ => Nat.lt_two_pow_self.le)
      subset_union_right le_rfl le_rfl⟩

theorem merkle_at_every_exponent : MerkleAtEveryExponent := by
  let _ := Scale.polynomial
  refine ⟨fun τ E hard below one secure => ?_, fun τ E hard below one secure => ?_⟩
  · obtain ⟨σ, nonneg, le, counting, μ, cost, listing⟩ := balance_sums hard below one secure
    have pos : (0 : ℝ) < σ := by nlinarith
    exact ⟨σ, μ, by exact_mod_cast pos, cost, (gap_of_threeXor nonneg le cost one counting listing).merkle,
      (gap_of_threeSum nonneg le cost one counting listing).merkle⟩
  · obtain ⟨σ, nonneg, lt, counting, μ, cost, listing⟩ := balance_triangles omega_le_three hard below one secure
    have pos : (0 : ℝ) < σ := by nlinarith
    exact ⟨σ, μ, by exact_mod_cast pos, cost, (gap_of_triangles nonneg lt cost one counting listing).merkle⟩

/-- The count takes less than `n ^ 2.9489`, and the listing less than `n ^ 2.9493`. -/
theorem headline_for_paths : HeadlineForPaths := fun published => by
  obtain ⟨protocol, implements, gap⟩ := merkle_from_shortestPaths 0.159 2.95 0.3181 1.34 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by push_cast; linarith) (by norm_num)
  exact ⟨protocol, implements, gap.weaken (fun _ => le_rfl) (by norm_num) subset_union_right le_rfl le_rfl⟩

theorem exhaustive_search : ExhaustiveSearch := fun σ _ pos =>
  have nonneg : 0 ≤ (σ : ℝ) := by exact_mod_cast pos.le
  ⟨triples_broken nonneg, triangles_broken nonneg⟩

end MerklePuzzles
