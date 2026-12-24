import CoinFlipping.Teams.SpectralSample.Weights
import Shared.LinearAlgebra.Numerical
import Shared.Probability.Concentration.Binomial

/-!
# Averaging over the set of free variables

A `1/4`-random set `J` contains a given `j`-tuple with probability at least `4 ^ (-j)`. Jensen's inequality, conditioned
on this event, shows that weights depending on `J` may be replaced by their average.
-/

namespace CoinFlipping

open Finset Real

variable {n j : ℕ}

/-- Jensen's inequality for the decreasing convex function `(a, b) ↦ 2 ^ (-a) b ^ (-t)`. -/
private theorem jensen_two_powers {Ω : Type} (ν : Law Ω) {a b : Ω → ℝ} {A B t : ℝ} (ht : 0 ≤ t) (pos : ∀ ω, 0 < b ω)
    (ha : ν.ex a ≤ A) (hb : ν.ex b ≤ B) : 2 ^ (-A) * B ^ (-t) ≤ ν.ex fun ω => 2 ^ (-a ω) * b ω ^ (-t) := by
  have mean := ν.ex_pos pos
  simp only [rpow_def_of_pos two_pos, rpow_def_of_pos (pos _), rpow_def_of_pos (mean.trans_le hb), ← exp_add]
  refine le_trans (exp_le_exp.2 ?_) (ν.jensen_exp _)
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_neg, Law.ex_mul_const]
  linarith [mul_le_mul_of_nonneg_left ha (log_nonneg one_le_two),
    mul_le_mul_of_nonneg_right ((ν.jensen_log fun ω _ => pos ω).trans (log_le_log mean hb)) ht]

/-- Given that `J` contains `T`, it contains a quarter of the other elements of `S` on average. -/
private theorem ex_card_inter_cond (S T : Finset (Fin n)) :
    (((randomSubset (Fin n) (1 / 4)).cond (T ⊆ ·)).ex fun J => #(S ∩ J)) ≤ (#S + 3 * #T) / 4 := by
  have superset := pr_randomSubset_superset (ι := Fin n) (p := 1 / 4) (by norm_num) (by norm_num)
  have pos : (0 : ℝ) < (1 / 4) ^ #T := pow_pos (by norm_num) _
  have each (i : Fin n) :
      ((randomSubset (Fin n) (1 / 4)).cond (T ⊆ ·)).pr (i ∈ ·) = 1 / 4 + if i ∈ T then 3 / 4 else 0 := by
    rw [Law.pr_cond (superset T ▸ pos), superset T,
      Law.pr_congr _ (F := (insert i T ⊆ ·)) fun J => by rw [insert_subset_iff, and_comm], superset, div_eq_iff pos.ne']
    split_ifs with h
    · rw [insert_eq_of_mem h]; ring
    · rw [card_insert_of_notMem h]; ring
  simp only [← filter_mem_eq_inter]
  rw [Law.ex_card_filter _ S fun i (J : Finset (Fin n)) => i ∈ J]
  simp only [each, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  linarith [(Nat.cast_le (α := ℝ)).2 (card_le_card (inter_subset_right : S ∩ T ⊆ T))]

/-- The average over `J` in equation (7.3) controls the rarity of `S` under the averaged weights. -/
theorem TupleWeights.average_free_variables (hj : 1 ≤ j) (w : Finset (Fin n) → TupleWeights n j) (S : Finset (Fin n)) :
    2 ^ (-(3 * #S / (j + j) : ℝ)) * (average (randomSubset (Fin n) (1 / 4)) w).rarity S ≤ 5 * 4 ^ j *
      (randomSubset (Fin n) (1 / 4)).ex fun J => 2 ^ (-((#S + 2 * #(S ∩ J)) / j : ℝ)) * (w J).rarity (S ∩ J) := by
  have j0 : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have nonneg (J) : 0 ≤ 2 ^ (-((#S + 2 * #(S ∩ J)) / j : ℝ)) * (w J).rarity (S ∩ J) :=
    mul_nonneg (rpow_nonneg two_pos.le _) (rarity_nonneg _ _)
  obtain h | ⟨U, hU, h⟩ := (average (randomSubset (Fin n) (1 / 4)) w).rarity_cases S <;> rw [h]
  · exact (mul_zero _).trans_le (mul_nonneg (by positivity) (Law.ex_nonneg _ _ nonneg))
  -- Condition on the event that `J` contains the lightest tuple `U`.
  have few : #(univ.image U) ≤ j := card_image_le.trans (by simp)
  have size := ex_card_inter_cond S (univ.image U)
  have chance := pr_randomSubset_superset (p := 1 / 4) (by norm_num) (by norm_num) (univ.image U)
  generalize randomSubset (Fin n) (1 / 4) = μ at size chance ⊢
  have conditioning {φ : Finset (Fin n) → ℝ} (hφ : ∀ J, 0 ≤ φ J) :
      (μ.cond (univ.image U ⊆ ·)).ex φ ≤ 4 ^ j * μ.ex φ := by
    rw [Law.ex_cond (chance ▸ pow_pos (by norm_num) _), chance, one_div, inv_pow, div_inv_eq_mul, mul_comm]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) few) (μ.ex_mono fun J => by split_ifs <;> simp [hφ])
      (μ.ex_nonneg _ fun J => by split_ifs <;> simp [hφ]) (by positivity)
  have jensen := jensen_two_powers (μ.cond (univ.image U ⊆ ·)) (a := fun J => (#S + 2 * #(S ∩ J)) / j)
    (A := 3 * #S / (j + j) + 3 / 2) (t := (3 * j)⁻¹) (by positivity) (fun J => (w J).pos U)
    (by rw [Law.ex_div_const, Law.ex_add, Law.ex_const, Law.ex_const_mul, div_le_iff₀ j0,
          show (3 * #S / (j + j) + 3 / 2 : ℝ) * j = 3 / 2 * (#S + j) by field_simp; ring]
        linarith [(Nat.cast_le (α := ℝ)).2 few])
    (conditioning fun J => ((w J).pos U).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (jensen.trans ((Law.ex_mono_support _ fun J hJ => ?_).trans (conditioning nonneg))) (by norm_num))
  · have pos := (average μ w).pos U
    have loss : (1 : ℝ) ≤ 5 * (2 ^ (-(3 / 2) : ℝ) * 4 ^ (-(1 / 3) : ℝ)) := by numerical
    rw [show (μ.ex fun J => (w J).weight U) = (average μ w).weight U from rfl, neg_add, rpow_add two_pos,
      mul_rpow (by positivity) pos.le, ← rpow_natCast, ← rpow_mul (by norm_num),
      show j * -(3 * j : ℝ)⁻¹ = -(1 / 3) by field_simp]
    exact (le_mul_of_one_le_left (mul_nonneg (rpow_nonneg two_pos.le _) (rpow_nonneg pos.le _)) loss).trans_eq (by ring)
  · have free := ((Law.mem_support_cond (chance ▸ pow_pos (by norm_num) _)).1 hJ).2
    exact mul_le_mul_of_nonneg_left ((w J).le_rarity fun k => mem_inter.2 ⟨hU k, free (by simp)⟩)
      (rpow_nonneg two_pos.le _)

end CoinFlipping
