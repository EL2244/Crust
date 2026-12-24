import WeightedVote.Vote.Basic
import Shared.Probability.Basic
import Shared.Probability.Concentration.Hoeffding

/-!
# A level of coins

Three facts about the sum `B` of `T` uniform signs. It is symmetric, it is rarely large, and near the middle its
distribution is almost the same at `z - 2` as at `z + 2`.
-/

namespace WeightedVote.Coins
open Complexity Cryptography

variable {T : ℕ}

/-- Counting in two ways the turns of one coin from `-1` to `+1`. -/
theorem ex_turn_coin (φ : ℤ → ℝ) : ((unif (Str T)).ex fun v => (T - tally v) * φ (tally v + 2)) =
    (unif (Str T)).ex fun v => (T + tally v) * φ (tally v) := by
  have turn (t : Fin T) : ((unif (Str T)).ex fun v => (1 - sign (v t)) * φ (tally v + 2)) =
      (unif (Str T)).ex fun v => (1 + sign (v t)) * φ (tally v) := by
    rw [← ex_unif_comp (law_add_right (Pi.single t 1 : Str T))]
    refine congrArg _ (funext fun v => ?_)
    have turned : v + Pi.single t 1 = Function.update v t (v t + 1) := funext fun i => by by_cases h : i = t <;> simp [h]
    rw [turned, tally_update, Function.update_self, sign_add_one]
    rcases sign_eq_or (v t) with h | h <;> rw [h]
    · rw [show tally v - 1 + -1 + 2 = tally v by ring]
      simp
    · simp
  have sum := Finset.sum_congr (s₁ := .univ) rfl fun t _ => turn t
  rw [← Law.ex_sum, ← Law.ex_sum] at sum
  simpa [← Finset.sum_mul, Finset.sum_add_distrib, tally] using sum

/-- The ratio of neighbouring binomial coefficients. -/
theorem mass_tally_step (T : ℕ) (z : ℤ) :
    (T - z) * (law (@tally T)).mass z = (T + z + 2) * (law (@tally T)).mass (z + 2) := by
  rw [Law.mass, Law.mass, pr_law, pr_law, Law.pr_eq, Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_const_mul]
  refine (congrArg _ (funext fun v => ?_)).trans
    ((ex_turn_coin (T := T) fun y => if y = z + 2 then 1 else 0).trans (congrArg _ (funext fun v => ?_)))
  · by_cases h : tally v = z <;> simp [h]
  · by_cases h : tally v = z + 2 <;> simp [h, add_assoc]

/-- Within `β T / 2` of the middle, the two bell curves `B + 2` and `B - 2` differ by a fraction `β` at most. -/
theorem abs_mass_tally_sub_le {β : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) {z : ℤ} (hz : |(z : ℝ)| ≤ β * T / 2) :
    |(law (@tally T)).mass (z - 2) - (law (@tally T)).mass (z + 2)| ≤
      β * ((law (@tally T)).mass (z - 2) + (law (@tally T)).mass (z + 2)) := by
  have lower := mass_tally_step T (z - 2)
  have upper := mass_tally_step T z
  have nonneg := add_nonneg ((law (@tally T)).mass_nonneg (z - 2)) ((law (@tally T)).mass_nonneg (z + 2))
  rw [sub_add_cancel] at lower
  generalize (law (@tally T)).mass (z - 2) = a, (law (@tally T)).mass (z + 2) = b at *
  push_cast at lower
  have T0 : (0 : ℝ) < T := mod_cast hT
  have pos : (0 : ℝ) < T * (T + 1) + (T + z ^ 2) := by positivity
  have ratio : (T * (T + 1) + (T + z ^ 2)) * (a - b) = z * (2 * (T + 1) * (a + b)) := by
    linear_combination (T - z) * lower + (T + z) * upper
  refine le_of_mul_le_mul_left ?_ pos
  calc (T * (T + 1) + (T + z ^ 2)) * |a - b| = |(z : ℝ)| * (2 * (T + 1) * (a + b)) := by
        rw [← abs_of_pos pos, ← abs_mul, ratio, abs_mul, abs_of_nonneg (a := 2 * (T + 1) * (a + b)) (by positivity)]
    _ ≤ β * T / 2 * (2 * (T + 1) * (a + b)) := by gcongr
    _ = (T * (T + 1) + 0) * (β * (a + b)) := by ring
    _ ≤ _ := by gcongr; positivity

/-- Hoeffding's inequality. -/
theorem pr_le_abs_tally {t : ℝ} (ht : 0 ≤ t) :
    ((unif (Str T)).pr fun v => t ≤ |(tally v : ℝ)|) ≤ 2 * Real.exp (-(t ^ 2 / (2 * T))) := by
  simp only [unif_fun, tally, Int.cast_sum]
  exact Law.hoeffding_centered_abs _ _ (X := fun _ b => (sign b : ℝ)) (c := fun _ => 1)
    (fun _ _ => by simp [ex_unif_F2]) (fun _ _ b => mod_cast (abs_sign b).le) (by simp) ht

end WeightedVote.Coins
