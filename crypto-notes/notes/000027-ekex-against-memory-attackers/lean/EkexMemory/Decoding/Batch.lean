import Shared.Probability.Computing.Binomial

/-! # The numbers f_p and π_w of a batch of 400 runs -/

namespace EkexMemory
open Finset

/-- If 400 independent runs are each kept with probability between 0.7355 and 0.7401, and disagreeing with probability
at most 0.000625, then the batch is accepted except with probability 0.0022. -/
theorem pr_not_accepted_le {ι : Type} [Fintype ι] (runs : Fintype.card ι = 400) {α : ι → Type} (run : ∀ i, Law (α i))
    (kept wrong : ∀ i, α i → Prop) [∀ i, DecidablePred (kept i)] [∀ i, DecidablePred (wrong i)]
    (often : ∀ i, 0.7355 ≤ (run i).pr (kept i)) (notAlways : ∀ i, (run i).pr (kept i) ≤ 0.7401)
    (rare : ∀ i, (run i).pr (wrong i) ≤ 0.000625) :
    ((Law.pi run).pr fun x =>
      ¬(269 ≤ #{i | kept i (x i)} ∧ #{i | kept i (x i)} ≤ 336 ∧ #{i | wrong i (x i)} ≤ 4)) ≤ 0.0022 := by
  have tooFew := Law.pr_count_lt_le run kept (p := (7355 / 10000 : ℚ)) (by norm_num) (by norm_num)
    (fun i => le_trans (by norm_num) (often i)) 269
  have tooMany := Law.pr_count_gt_le run kept (p := (7401 / 10000 : ℚ)) (by norm_num) (by norm_num)
    (fun i => (notAlways i).trans (by norm_num)) 336
  have tooWrong := Law.pr_count_gt_le run wrong (p := (625 / 1000000 : ℚ)) (by norm_num) (by norm_num)
    (fun i => (rare i).trans (by norm_num)) 4
  rw [runs, pr_binomial_eq (by norm_num) (by norm_num)] at tooFew tooMany tooWrong
  have computed : binomialProbRat 400 (7355 / 10000) (· < 269) + (binomialProbRat 400 (7401 / 10000) (336 < ·) +
      binomialProbRat 400 (625 / 1000000) (4 < ·)) ≤ 22 / 10000 := by decide +kernel
  have total := (Rat.cast_le (K := ℝ)).mpr computed
  rw [Rat.cast_add, Rat.cast_add] at total
  have union := add_le_add tooFew ((Law.pr_or_le _ _ _).trans (add_le_add tooMany tooWrong))
  exact (Law.pr_le_add _ fun x h => by omega).trans (union.trans (total.trans (by norm_num)))

/-- The fraction of strings of 400 bits whose weight is within 8 of 200. -/
theorem le_pr_almostBalanced {ι : Type} [Fintype ι] (runs : Fintype.card ι = 400) :
    1 / 1.6539 ≤ (unif (ι → Bool)).pr fun a => 192 ≤ #{i | a i = true} ∧ #{i | a i = true} ≤ 208 := by
  have half : (unif Bool).pr (· = true) = (1 / 2 : ℚ) := by rw [pr_unif_eq]; norm_num
  rw [← Law.pr_map _ (fun a : ι → Bool => #{i | a i = true}) fun k => 192 ≤ k ∧ k ≤ 208, unif_fun,
    Law.iid_map_count (unif Bool) univ (· = true), card_univ, runs, half, pr_binomial_eq (by norm_num) (by norm_num)]
  refine le_trans (by norm_num) (Rat.cast_le.mpr (?_ : (10000 / 16539 : ℚ) ≤ _))
  decide +kernel

end EkexMemory
