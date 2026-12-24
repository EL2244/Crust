import FiveNGates.Definitions
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Entropy.Binary

/-! # Counting subcubes and small sets -/

noncomputable section

namespace FiveNGates

open Finset Real

variable {n : ℕ}

/-- The strings that agree with `t` outside `M`. -/
def subcube (M : Finset (Fin n)) (t : BitString n) : Finset (BitString n) :=
  Fintype.piFinset fun x => if x ∈ M then univ else {t x}

theorem mem_subcube {M : Finset (Fin n)} {t t' : BitString n} : t' ∈ subcube M t ↔ ∀ x ∉ M, t' x = t x :=
  Fintype.mem_piFinset.trans (forall_congr' fun x => by by_cases h : x ∈ M <;> simp [h])

theorem card_subcube (M : Finset (Fin n)) (t : BitString n) : (#(subcube M t) : ℝ) = 2 ^ (#M : ℝ) := by
  simp [subcube, Fintype.card_piFinset, apply_ite Finset.card]

/-- At most `2 ^ (n / 10 ^ 7)` sets have fewer than `n / 10 ^ 9` elements. -/
theorem card_small_sets_le (n : ℕ) : #{M : Finset (Fin n) | #M < (n : ℝ) / 10 ^ 9} ≤ (2 : ℝ) ^ (n / 10 ^ 7 : ℝ) := by
  refine (card_small_subsets_le (p := 1 / 10 ^ 9) (by norm_num) (by norm_num) _ fun M hM => ?_).trans
    (rpow_le_rpow_of_exponent_le one_le_two ?_) <;> rw [Fintype.card_fin]
  · linarith [(mem_filter.1 hM).2]
  · have entropy : binaryEntropy (1 / 10 ^ 9) ≤ 1 / 10 ^ 7 := by
      have : logb 2 (exp 1 / (1 / 10 ^ 9)) ≤ 32 := by
        rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_ofNat, div_div_eq_mul_div]
        linarith [exp_one_lt_three]
      linarith [binaryEntropy_le_mul_logb (p := 1 / 10 ^ 9) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left entropy n.cast_nonneg]

end FiveNGates
