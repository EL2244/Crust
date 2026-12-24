import EarlyWarning.Failure.Terms
import EarlyWarning.Failure.Weights

/-!
# The sum over the weights and the overlap (Step 3 of Section 8.2)

The bound on the product almost never exceeds 16, and the kernel computes a lower bound on how far below 16 it is on
average. For that, all probabilities can be rounded down, and unlikely terms can be left out.
-/

namespace EarlyWarning.Failure
open Finset

/-- The mean of a function of the weights and the overlap of two independent error vectors. -/
noncomputable def pairMean (φ : (m m' o : ℕ) → ℝ) : ℝ :=
  (χ t).ex fun f => (χ t).ex fun f' => φ #(supp f) #(supp f') #(supp f ∩ supp f')

/-- The weights are independent, and given them the overlap is hypergeometric. -/
theorem pairMean_eq (φ : ℕ → ℕ → ℕ → ℝ) :
    pairMean φ = (χ t).ex fun f => (χ t).ex fun f' => (overlap (supp f) (supp f')).ex (φ #(supp f) #(supp f')) :=
  Law.ex_congr _ fun f => ex_overlap t (supp f) (φ #(supp f))

theorem weights_fit {f f' : ErrorVector} (hf : f ∈ (χ t).support) (hf' : f' ∈ (χ t).support) : #(supp f) + #(supp f') ≤ n :=
  (add_le_add (card_supp_le hf) (card_supp_le hf')).trans (by norm_num [t_eq, n_eq])

/-- The values above 16 contribute next to nothing. -/
theorem pairMean_above_le : (pairMean fun m m' o => max 0 (productBound m m' o - 16)) ≤ 13 ^ J * (3 / 2 ^ 80) := by
  have rare {m m' : ℕ} (hm : m ≤ t) (hm' : m' ≤ t) (fit : m + m' ≤ n) (o : ℕ) : max 0 (productBound m m' o - 16) ≤
      13 ^ J * ((if m ≤ 350 then 1 else 0) + (if m' ≤ 350 then 1 else 0) + if 80 ≤ o then 1 else 0) := by
    have always := productBound_le_always fit o
    have nonneg : (0 : ℝ) ≤ 13 ^ J := by positivity
    rw [t_eq] at hm hm'
    split_ifs <;> refine max_le (by linarith) ?_
    any_goals linarith
    linarith [productBound_le_typical (m := m) (m' := m') (o := o) (by omega) (by omega) (by omega)]
  calc (pairMean fun m m' o => max 0 (productBound m m' o - 16))
    _ ≤ (χ t).ex fun f => (χ t).ex fun f' =>
        13 ^ J * ((if #(supp f) ≤ 350 then 1 else 0) + (if #(supp f') ≤ 350 then 1 else 0) + 1 / 2 ^ 80) := by
      rw [pairMean_eq]
      refine Law.ex_mono_support _ fun f hf => Law.ex_mono_support _ fun f' hf' =>
        (Law.ex_mono _ (rare (card_supp_le hf) (card_supp_le hf') (weights_fit hf hf'))).trans ?_
      rw [Law.ex_const_mul, Law.ex_add, Law.ex_const, ← Law.pr_eq]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (pr_large_overlap_le ?_)) (by positivity)
      rw [card_position]
      exact (Nat.mul_le_mul_left 6 (Nat.mul_le_mul (card_supp_le hf') (card_supp_le hf))).trans (by norm_num [t_eq])
    _ ≤ 13 ^ J * (3 / 2 ^ 80) := by
      simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const, ← Law.pr_eq]
      exact mul_le_mul_of_nonneg_left (by linarith [pr_light_le]) (by positivity)

/-- The computation, with 1815 terms. -/
theorem room_evaluated :
    299996210 * unit ^ J ≤ 10000000 * lowerMean deficitTable fun d => lowerMean deficitTable fun d' =>
      lowerMean (overlapTable (t - d) (t - d')) (room (t - d) (t - d')) := by
  unfold room upperEnd lowerEnd ηFloor deficitTable weightOdds
  rw [t_eq, q_eq, J_eq]
  decide +kernel

/-- On average the bound is almost 15 below 16. -/
theorem le_pairMean_below : 14.9998105 ≤ pairMean fun m m' o => max 0 (16 - productBound m m' o) := by
  have divide {u r : ℕ} {x : ℝ} (evaluated : 299996210 * u ≤ 10000000 * r) (pos : 0 < u) (le : r ≤ 2 * u * x) :
      14.9998105 ≤ x := by
    have evaluated : (299996210 * u : ℝ) ≤ 10000000 * r := by exact_mod_cast evaluated
    exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.2 pos)
  refine divide room_evaluated (Nat.pow_pos (by norm_num [unit])) ?_
  rw [pairMean_eq, Nat.cast_pow, ← Law.ex_const_mul]
  refine below_deficitTable.lowerMean_map_le fun f hf => ?_
  rw [← Law.ex_const_mul]
  refine below_deficitTable.lowerMean_map_le fun f' hf' => ?_
  rw [Nat.sub_sub_self (card_supp_le hf), Nat.sub_sub_self (card_supp_le hf'), ← Law.ex_const_mul]
  exact (below_overlapTable (weights_fit hf hf')).lowerMean_le fun o _ => room_le (weights_fit hf hf') o

theorem pairMean_productBound_le : pairMean productBound ≤ 1.00019 := by
  have split (φ : ℕ → ℕ → ℕ → ℝ) :
      pairMean φ = 16 - (pairMean fun m m' o => max 0 (16 - φ m m' o)) + pairMean fun m m' o => max 0 (φ m m' o - 16) := by
    have (x : ℝ) : x = 16 - max 0 (16 - x) + max 0 (x - 16) := by rcases le_total x 16 with h | h <;> simp [h]
    refine (congrArg pairMean (funext₃ fun m m' o => this (φ m m' o))).trans ?_
    simp only [pairMean, Law.ex_add, Law.ex_sub, Law.ex_const]
  have above := pairMean_above_le
  rw [J_eq] at above
  linarith [split productBound, le_pairMean_below]

end EarlyWarning.Failure
