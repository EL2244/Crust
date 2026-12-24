import StatisticalDifference.Exponent
import StatisticalDifference.LowerBound.Margin
import StatisticalDifference.Statements
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Numerical

/-!
# The lower bound for black boxes (Section 7)

Two distributions of the bias, a far one and a near one, have the same moments up to `2 ^ (-R / 128)` (`Duality`, `Moments`).
We hide them in random functions (`Tables`, `Concentration`). An algorithm with `q` queries has the same expected entropy on
both, up to about `q` times that error (`Comparison`, `Hybrid`, `Instances`). So no difference of two entropies can decide the
problem with few queries (`Margin`). A reduction to Entropy Difference is such a difference, and a polarization yields one.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography Real

namespace LowerBound

theorem logb_card_str (ℓ : ℕ) : logb 2 (Fintype.card (Str ℓ)) = ℓ := by simp [logb_pow, logb_self_eq_one one_lt_two]

/-- A fair bit `B` selects one of two black boxes, which gives a sample `S`. Then `-H(B | S) = H(S) - H(B, S)` is an entropy
difference. -/
theorem isEntropyDifference_equivocation {m q ℓ : ℕ} {N : ℝ} (D : F2 → BlackBox m q ℓ) (short : ℓ ≤ N) :
    IsEntropyDifference q N fun C => -equivocation fun b => (D b).output C := by
  let labelled := labelledSample fun b => (D b).algorithm
  have few (p) (h : p ∈ labelled.support) (C) : (p.2.asked C).length ≤ q := by
    obtain ⟨b, -, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨A, mem, rfl⟩ := Law.mem_support_map.1 h
    exact (D b).few_queries A mem C
  refine ⟨Str ℓ, F2 × Str ℓ, inferInstance, inferInstance, labelled.map Prod.snd, labelled.map fun p => p.2.map (p.1, ·),
    fun A h => ?_, fun A h => ?_, by linarith [logb_card_str ℓ], ?_, fun C => ?_⟩
  · obtain ⟨p, mem, rfl⟩ := Law.mem_support_map.1 h
    exact few p mem
  · obtain ⟨p, mem, rfl⟩ := Law.mem_support_map.1 h
    simpa only [QueryAlg.asked_map] using few p mem
  · rw [show Fintype.card (F2 × Str ℓ) = Fintype.card (Str (ℓ + 1)) by simp [pow_succ'], logb_card_str, Nat.cast_succ]
    linarith
  · simp only [equivocation, Law.condEntropy, neg_sub, outputEntropy, Law.map_map, QueryAlg.run_map]
    rfl

end LowerBound

open LowerBound

/-- **Theorem 7.2.** -/
theorem reduction_lower_bound : ReductionLowerBound := by
  refine ⟨224, fun m long α β q ℓ β0 α1 gap short ⟨X, Y, decides⟩ => ?_⟩
  have length := (logb_card_str ℓ).trans_le (short.trans (le_add_of_nonneg_right zero_le_one))
  have difference : IsEntropyDifference q (2 ^ (m / 16 : ℝ)) fun C => (X.output C).entropy - (Y.output C).entropy :=
    ⟨_, _, _, _, X.algorithm, Y.algorithm, X.few_queries, Y.few_queries, length, length, fun _ => rfl⟩
  refine le_trans (min_le_min ?_ le_rfl)
    (difference.many_queries (high := 1) (low := -1) decides long rfl β0 α1 gap le_rfl le_rfl (by norm_num))
  linarith [rpow_pos_of_pos two_pos (R α β / 128)]

/-- After polarization, the entropy of the secret bit given one sample decides the problem. -/
theorem polarization_lower_bound : PolarizationLowerBound := by
  refine ⟨224, fun m long α β q ℓ β0 α1 gap short ⟨D₀, D₁, polarized⟩ => ?_⟩
  let D (b : F2) := if b = 0 then D₀ else D₁
  have sixth : binaryEntropy (1 / 6) ≤ 49 / 75 := by unfold binaryEntropy; numerical
  have decides : Decides α β (-(49 / 75)) (-(2 / 3)) fun C => -equivocation fun b => (D b).output C := fun C => by
    have upper : _ ≤ binaryEntropy ((1 - statDist (D₀.output C) (D₁.output C)) / 2) := equivocation_le fun b => (D b).output C
    have lower : 1 - statDist (D₀.output C) (D₁.output C) ≤ _ := le_equivocation fun b => (D b).output C
    refine ⟨fun far => neg_le_neg ((upper.trans ?_).trans sixth), fun near => neg_le_neg (by linarith [(polarized C).2 near])⟩
    exact binaryEntropy_le_binaryEntropy (by linarith [statDist_le_one (D₀.output C) (D₁.output C)])
      (by linarith [(polarized C).1 far]) (by norm_num)
  refine le_trans (min_le_min ?_ le_rfl) ((isEntropyDifference_equivocation D short).many_queries decides long rfl β0 α1 gap
    (by norm_num) (by norm_num) (by norm_num))
  linarith [rpow_pos_of_pos two_pos (R α β / 128)]

/-- For thresholds away from 0 and 1 and long inputs, the bound is exponential in the inverse of the gap. -/
theorem polarization_lower_bound_away {α β δ : ℝ} (pos : 0 < δ) (low : δ ≤ β) (gap : β < α) (high : α ≤ 1 - δ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ q ℓ : ℕ, (ℓ : ℝ) ≤ 2 ^ (m / 16 : ℝ) → HasBlackBoxPolarization α β (1 / 3) m q ℓ →
      (2 : ℝ) ^ (δ ^ 2 / (α - β) / 128) / 300 ≤ q := by
  obtain ⟨m₀, bound⟩ := polarization_lower_bound
  have large (γ B : ℝ) (pos : 0 < γ) :
      ∀ᶠ m : ℕ in Filter.atTop, 1 / (2 : ℝ) ^ (m / 16 : ℝ) ≤ γ ∧ B ≤ (2 : ℝ) ^ (m / 16 : ℝ) := by growth
  filter_upwards [large _ (2 ^ (δ ^ 2 / (α - β) / 128) / 300) (sub_pos.2 gap), Filter.eventually_ge_atTop m₀]
    with m ⟨wide, long⟩ le q ℓ short polarizes
  refine (le_min ?_ long).trans (bound m le α β q ℓ (by linarith) (by linarith) wide short polarizes)
  gcongr
  exacts [one_le_two, le_R pos low gap high]

end StatisticalDifference
