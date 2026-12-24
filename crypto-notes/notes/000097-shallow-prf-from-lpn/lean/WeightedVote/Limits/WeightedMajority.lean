import Shared.Probability.Concentration.Moments
import Shared.Probability.Concentration.Jensen
import WeightedVote.Vote.Basic

/-!
# How much a voter sways a weighted majority

The votes are independent coins, with any real weights. The *sway* of a voter is the correlation of its vote with the
result. Heavier voters have more sway, and the weighted sum of all sways is the mean margin of victory. Khintchine's
inequality bounds that margin, and so the sway of the heaviest voters.
-/

noncomputable section
namespace WeightedVote.WeightedMajority
open Complexity Finset

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {i j : ι}

/-- The weighted sum of the votes `v`. -/
def margin (w : ι → ℝ) (v : ι → F2) : ℝ := ∑ i, w i * sign (v i)

/-- The winning side, as `+1` or `-1`. -/
def result (w : ι → ℝ) (v : ι → F2) : ℝ := if 0 < margin w v then 1 else -1

/-- The correlation of the result with the vote of `i`. -/
def sway (w : ι → ℝ) (i : ι) : ℝ := (unif (ι → F2)).ex fun v => result w v * sign (v i)

private theorem sign_cases (b : F2) : (sign b : ℝ) = 1 ∨ (sign b : ℝ) = -1 := mod_cast sign_eq_or b

private theorem sign_sq (b : F2) : (sign b : ℝ) ^ 2 = 1 := by rcases sign_cases b with h | h <;> simp [h]

private theorem ex_sign : ((unif F2).ex fun b => sign b) = 0 := by simp [ex_unif_F2]

theorem sum_mul_sway (S : Finset ι) (u : ι → ℝ) :
    ∑ i ∈ S, u i * sway w i = (unif (ι → F2)).ex fun v => result w v * ∑ i ∈ S, u i * sign (v i) := by
  simp only [mul_sum, Law.ex_sum, sway, ← Law.ex_const_mul, mul_left_comm]

/-- A heavier voter has more sway. If the two voters disagree and swap their votes, the margin moves toward the new vote
of the heavier one. -/
theorem sway_mono (heavier : w i ≤ w j) : sway w i ≤ sway w j := by
  classical
  obtain rfl | ne := eq_or_ne i j
  · exact le_rfl
  let swap (v : ι → F2) : ι → F2 := fun k => v (Equiv.swap i j k)
  let gain (v : ι → F2) : ℝ := result w v * (sign (v j) - sign (v i))
  have moves (v : ι → F2) : margin w v - margin w (swap v) = (w j - w i) * (sign (v j) - sign (v i)) := by
    rw [margin, margin, ← sum_sub_distrib, Fintype.sum_eq_add i j ne]
    · simp only [swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · intro k hk
      simp [swap, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
  have pair (v : ι → F2) : 0 ≤ gain v + gain (swap v) := by
    have := moves v
    have hi : swap v i = v j := by simp [swap]
    have hj : swap v j = v i := by simp [swap]
    simp only [gain, result, hi, hj]
    rcases sign_cases (v i) with a | a <;> rcases sign_cases (v j) with b | b <;> rw [a, b] at this ⊢ <;>
      split_ifs <;> linarith
  have uniform : law swap = unif _ := law_bijective (Function.Involutive.bijective fun v => by simp [swap])
  have mean := (unif (ι → F2)).ex_nonneg _ pair
  rw [Law.ex_add, ex_unif_comp uniform gain] at mean
  simp only [gain, mul_sub, Law.ex_sub] at mean
  unfold sway
  linarith

/-- The sway of a heaviest voter, from below. -/
theorem le_sway (nonneg : ∀ i, 0 ≤ w i) (heaviest : ∀ i, w i ≤ w j) : √((∑ i, w i ^ 2) / 3) ≤ (∑ i, w i) * sway w j :=
  calc _ ≤ (unif (ι → F2)).ex fun v => |margin w v| := unif_fun ι F2 ▸ Law.khintchine_lower sign_sq ex_sign univ w
    _ = (unif (ι → F2)).ex fun v => result w v * margin w v := Law.ex_congr _ fun v => by
      unfold result
      split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_nonpos (not_lt.1 h), neg_one_mul]
    _ = ∑ i, w i * sway w i := (sum_mul_sway univ w).symm
    _ ≤ ∑ i, w i * sway w j := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sway_mono (heaviest i)) (nonneg i)
    _ = _ := (sum_mul ..).symm

/-- A voter has little sway if many others are at least as heavy. -/
theorem sway_le (S : Finset ι) (heavier : ∀ i ∈ S, w j ≤ w i) : #S * sway w j ≤ √(#S) :=
  calc _ = ∑ _i ∈ S, 1 * sway w j := by simp
    _ ≤ ∑ i ∈ S, 1 * sway w i := sum_le_sum fun i hi => by simpa using sway_mono (heavier i hi)
    _ ≤ (unif (ι → F2)).ex fun v => |∑ i ∈ S, (1 : ℝ) * sign (v i)| := by
      rw [sum_mul_sway]
      refine Law.ex_mono _ fun v => ?_
      unfold result
      split_ifs
      exacts [(one_mul _).trans_le (le_abs_self _), (neg_one_mul _).trans_le (neg_le_abs _)]
    _ ≤ _ := (Law.ex_abs_le_sqrt_ex_sq _ _).trans_eq <| by
      rw [unif_fun, Law.ex_signs_sq sign_sq ex_sign S fun _ => 1]
      simp

/-- The probability that the result goes the way of the voter `i`. -/
theorem pr_agree (w : ι → ℝ) (i : ι) :
    ((unif (ι → F2)).pr fun v => 0 < margin w v ↔ sign (v i) = 1) = 1 / 2 + sway w i / 2 := by
  classical
  have point (v : ι → F2) :
      (if 0 < margin w v ↔ sign (v i) = 1 then 1 else 0) = 1 / 2 + result w v * sign (v i) / 2 := by
    by_cases wins : 0 < margin w v <;> by_cases votes : v i = 0 <;> norm_num [result, sign_eq_ite, wins, votes]
  rw [Law.pr_eq, Law.ex_congr _ point, Law.ex_add, Law.ex_const, Law.ex_div_const, sway]

end WeightedVote.WeightedMajority
