import SparseSearchToDecision.Threshold.Beyond
import SparseSearchToDecision.Threshold.Converse

/-!
# Search and decision have the same threshold

By Theorems 3.2 and 3.3, hardness of search at an exponent up to `t / 2` gives pseudorandomness at every smaller one.
Conversely, pseudorandomness gives hardness at the same exponent (`Threshold.Converse`). Search is not hard at any
other exponent (`Threshold.Beyond`).
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter

variable {k t : ℕ} {σ γ : ℝ}

/-! ## Hardness at one exponent gives pseudorandomness at every smaller one -/

theorem Reduces.pseudorandomAt {P : ℕ → Predicate k} {Hard : (ℕ → ℕ) → Prop}
    (reduces : Reduces .distinct P t σ γ Hard) (hard : ∀ c : ℕ, Hard (· ^ c)) (one_le : 1 ≤ σ)
    (below : σ < t / 2) (γ_pos : 0 < γ) : PseudorandomAt P σ := by
  have three := three_le_of_exponent one_le below
  obtain ⟨C, looksRandom⟩ := looksRandom_of_hard one_le below γ_pos (boundsOverlap_distinct k (by omega) σ)
  have bound := (looksRandom reduces hard).1
  refine ⟨t / 2 - σ, by linarith, fun c => ?_⟩
  have smaller : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (2 * σ - t) ≤ (n : ℝ) ^ (-(t / 2 - σ)) := by growth
  filter_upwards [bound c, smaller] with n bound smaller _ D circuit
  exact (bound D circuit).trans smaller

theorem SearchHard.pseudorandomAt {η : ℕ → ℝ} (hard : SearchHard (hypergraphs k (σ + γ)) η) (rate : NoiseRate γ η)
    (one_le : 1 ≤ σ) (below : σ < k / 2) (γ_pos : 0 < γ) : PseudorandomAt (k := k) (noisyXor ∘ η) σ :=
  (reduces_sparseLpn .distinct (three_le_of_exponent one_le below) one_le γ_pos rate).pseudorandomAt hard one_le below
    γ_pos

theorem OneWayAt.pseudorandomAt {P : Str k → F2} (oneWay : OneWayAt P (σ + γ)) (resilient : Resilient (t - 1) P)
    (one_le : 1 ≤ σ) (below : σ < t / 2) (γ_pos : 0 < γ) : PseudorandomAt (fun _ => deterministic P) σ :=
  (reduces_localFunction .distinct (three_le_of_exponent one_le below) resilient one_le γ_pos).pseudorandomAt oneWay
    one_le below γ_pos

/-! ## The equivalences -/

/-- The loss `γ` in the exponent is arbitrarily small, so it disappears on an open range of exponents. -/
theorem sameThreshold_of_small_loss {search decision : ℝ → Prop}
    (reduction : ∀ σ γ, 1 ≤ σ → 0 < γ → search (σ + γ) → decision σ)
    (converse : ∀ σ, 1 < σ → decision σ → search σ) : SameThreshold search decision :=
  ⟨reduction, fun σ₀ =>
    ⟨fun hard σ one_lt lt => reduction σ ((σ₀ - σ) / 2) one_lt.le (by linarith) (hard _ (by linarith) (by linarith)),
      fun pseudorandom σ one_lt lt => converse σ one_lt (pseudorandom σ one_lt lt)⟩⟩

theorem sparse_lpn_same_threshold : SparseLpnSameThreshold := fun k η three bounded =>
  sameThreshold_of_small_loss
    (fun σ γ one_le γ_pos hard => SearchHard.pseudorandomAt hard (bounded.noiseRate γ_pos) one_le
      (not_le.1 fun beyond => sparse_lpn_easy_beyond k η _ three bounded (by linarith) hard) γ_pos)
    fun _ one_lt pseudorandom => pseudorandom.searchHard one_lt bounded

theorem local_functions_same_threshold : LocalFunctionsSameThreshold := fun k P three balanced =>
  let ⟨t, resilient, correlated⟩ := balanced.exists_resilience
  sameThreshold_of_small_loss
    (fun σ γ one_le γ_pos oneWay => oneWay.pseudorandomAt resilient one_le (not_le.1 fun beyond =>
      local_functions_easy_beyond k t P _ three balanced correlated (by linarith) (by linarith) oneWay) γ_pos)
    fun _ one_lt pseudorandom => pseudorandom.oneWayAt one_lt

end SparseSearchToDecision
