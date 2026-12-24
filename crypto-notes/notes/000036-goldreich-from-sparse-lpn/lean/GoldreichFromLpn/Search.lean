import GoldreichFromLpn.Checks.Examples
import GoldreichFromLpn.Checks.LinearTests
import GoldreichFromLpn.Consequences.Search
import GoldreichFromLpn.Learning
import GoldreichFromLpn.LocalGenerators
import SparseSearchToDecision.Main

/-! # The two statements that use the paper on search and decision (note 000035)

No other proof of this project depends on that paper. -/

namespace GoldreichFromLpn

/-- **The remark after Corollary 3.5.** The reduction from search to decision loses a little in the exponent, and the
ranges in Corollary 3.4 are open. -/
theorem search_hardness_is_enough : SearchHardnessIsEnough := by
  have decision {σ τ : ℝ} (h : SearchAssumption σ) := h.decision (σ' := τ) SparseSearchToDecision.sparse_lpn_theorem
  refine ⟨fun σ hσ hard => ⟨fun σ' ⟨stretch, _⟩ γ ⟨hγ, small⟩ => ?_, ?_⟩, fun hard => ?_⟩
  · obtain ⟨τ, above, below⟩ := exists_between (show σ' + 2 * γ < σ by linarith)
    have hτ : 1 < τ := by linarith
    exact goldreich_from_weak_hardness τ hτ (decision hard hτ below) σ' ⟨stretch, by linarith⟩ γ ⟨hγ, by linarith⟩
  · obtain ⟨τ, hτ, below⟩ := exists_between hσ
    exact local_generators_from_sparse_lpn τ hτ (decision hard hτ below)
  · exact depth_three_is_hard_to_learn fun σ hσ => decision (hard (σ + 1) (by linarith)) hσ (lt_add_one σ)

theorem linear_tests_fail : LinearTestsFail := linearTestsFail_of_girth SparseSearchToDecision.girth_is_large

/-- The search assumption can fail too: it does if the noise is too rare. -/
theorem not_searchHard_of_rare_noise {k : ℕ} {σ δ : ℝ} (stretch : 1 < σ) (terms : σ < k / 2) (rare : 1 < δ) :
    ¬SparseLpnSearchHard k (fun n => ⌈(n : ℝ) ^ σ⌉₊) fun n => (n : ℝ) ^ (-δ) := fun hard =>
  let ⟨τ, hτ, below⟩ := exists_between stretch
  rare_noise_is_easy k τ hτ δ rare _ one_half_lt_one
    (hard.decision terms (by linarith) SparseSearchToDecision.sparse_lpn_theorem hτ below)

end GoldreichFromLpn
