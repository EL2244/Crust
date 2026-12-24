import CliqueToHypergraph.Definitions
import Shared.Probability.Concentration.WithoutReplacement

/-!
# A uniform set of vertices
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {n s : ℕ}

theorem powersetCard_univ_nonempty (h : s ≤ n) : (powersetCard s (univ : Finset (Fin n))).Nonempty :=
  powersetCard_nonempty.2 (by simpa using h)

/-- `uniformSubset n s` gives the same probability to each set of `s` vertices. -/
theorem uniformSubset_eq (h : s ≤ n) :
    uniformSubset n s = unifOn (powersetCard s univ) (powersetCard_univ_nonempty h) := by
  have e := univ_filter_card_eq (Fin n) s
  rw [uniformSubset, unif_cond _ (e ▸ powersetCard_univ_nonempty h)]
  simp only [e]

theorem card_of_mem_uniformSubset (h : s ≤ n) {S : Finset (Fin n)} (hS : S ∈ (uniformSubset n s).support) :
    S.card = s := by
  rwa [uniformSubset_eq h, support_unifOn, mem_powersetCard_univ] at hS

/-- A part that has a fraction `q` of the vertices, or more, nearly always gets half its share of the set. -/
theorem pr_uniformSubset_few (h : s ≤ n) (E : Finset (Fin n)) {q : ℝ} (hq : 0 ≤ q) (large : q * n ≤ E.card) :
    ((uniformSubset n s).pr fun S => ((S ∩ E).card : ℝ) < q * s / 2) ≤ Real.exp (-(q ^ 2 * s / 2)) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simpa [Nat.le_zero.1 h] using Law.pr_le_one _ _
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  have share : q ≤ (unif (Fin n)).pr (· ∈ E) := by
    rwa [pr_unif_mem, Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.2 pos)]
  rw [uniformSubset_eq h, show q ^ 2 * s / 2 = 2 * s * (q / 2) ^ 2 by ring]
  refine (Law.pr_mono _ fun S few => ?_).trans (hoeffding_subset_lower _ (· ∈ E) (by positivity))
  rw [filter_mem_eq_inter]
  linarith [mul_le_mul_of_nonneg_left share s.cast_nonneg]

end CliqueToHypergraph
