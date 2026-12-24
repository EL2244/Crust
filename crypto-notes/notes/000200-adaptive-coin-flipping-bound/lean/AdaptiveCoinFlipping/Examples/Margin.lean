import Shared.Probability.Gaussian.CentralLimit
import Shared.Probability.Concentration.Binomial

/-!
# The margin of many fair votes

The central limit theorem, in the form that majority needs. The threshold moves with the number of votes, so we start
from `Law.central_limit`, whose error bound is the same at every threshold.
-/

namespace AdaptiveCoinFlipping

open Filter Real Topology

/-- The probability that heads leads by at most `t` among `m` fair votes. -/
noncomputable def marginCDF (m : ℕ) (t : ℝ) : ℝ := (binomial m (1 / 2)).pr fun heads : ℕ => 2 * heads - m ≤ t

theorem abs_marginCDF_sub_le {m : ℕ} {η : ℝ} (hm : (0 : ℝ) < m) (hη : 0 < η) (large : 1 / √m ≤ η ^ 7) (t : ℝ) :
    |marginCDF m t - normalCDF (t / √m)| ≤ 5 * η := by
  have root_pos := sqrt_pos.2 hm
  have fair := ex_coin (p := 1 / 2) (by norm_num) (by norm_num)
  let X (vote : Bool) : ℝ := (2 * (if vote then 1 else 0) - 1) / √m
  have abs_X (vote : Bool) : |X vote| = 1 / √m := by cases vote <;> norm_num [X, abs_div, abs_of_pos root_pos]
  have variance : m * (1 / √m) ^ 2 = 1 := by rw [div_pow, sq_sqrt hm.le]; field_simp
  have margin : marginCDF m t = ((coin (1 / 2)).iid (Fin m)).pr fun votes => ∑ i, X (votes i) ≤ t / √m := by
    refine (congrArg (Law.pr · fun x : ℝ => 2 * x - m ≤ t) (binomial_map_cast m (1 / 2))).trans ?_
    simp only [Law.pr_map, X, ← Finset.sum_div, div_le_div_iff_of_pos_right root_pos, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [margin]
  refine Law.central_limit (X := fun _ => X) _ (fun _ => ?_) ?_ hη ?_ _
  · norm_num [fair, X, neg_div]
  · simpa only [← sq_abs (X _), abs_X, Law.ex_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  · simpa only [abs_X, Law.ex_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, pow_succ (1 / √m) 2, ← mul_assoc,
      variance, one_mul]

/-- The theorem of de Moivre and Laplace, for a threshold that tends to `c` standard deviations. -/
theorem tendsto_marginCDF {m : ℕ → ℕ} {t : ℕ → ℝ} {c : ℝ} (hm : Tendsto m atTop atTop)
    (ht : Tendsto (fun n => t n / √(m n)) atTop (𝓝 c)) :
    Tendsto (fun n => marginCDF (m n) (t n)) atTop (𝓝 (normalCDF c)) := by
  have root : Tendsto (fun n => √(m n)) atTop atTop := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.2 hm)
  refine ((continuous_normalCDF.tendsto c).comp ht).congr_dist (Metric.tendsto_nhds.2 fun η hη => ?_)
  have hη' : 0 < η / 6 := by positivity
  filter_upwards [hm.eventually_gt_atTop 0, (root.const_div_atTop 1).eventually_le_const (pow_pos hη' 7)]
    with n pos large
  rw [dist_zero_right, norm_of_nonneg dist_nonneg, dist_comm]
  exact (abs_marginCDF_sub_le (Nat.cast_pos.2 pos) hη' large (t n)).trans_lt (by linarith)

/-- If `k = ⌊c √n⌋` of `n` votes are set aside, then many remain, and `k` is `c` standard deviations of their
margin. -/
theorem tendsto_remaining_votes {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => n - ⌊c * √n⌋₊) atTop atTop ∧
      Tendsto (fun n : ℕ => ⌊c * √n⌋₊ / √(n - ⌊c * √n⌋₊ : ℕ)) atTop (𝓝 c) := by
  have root : Tendsto (fun n : ℕ => √n) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun n : ℕ => ⌊c * √n⌋₊ / √n) atTop (𝓝 c) := (tendsto_nat_floor_mul_div_atTop hc).comp root
  have few : Tendsto (fun n : ℕ => (⌊c * √n⌋₊ / n : ℝ)) atTop (𝓝 0) :=
    (ratio.div_atTop root).congr fun n => by rw [div_div, mul_self_sqrt n.cast_nonneg]
  have most : Tendsto (fun n : ℕ => (1 - ⌊c * √n⌋₊ / n : ℝ)) atTop (𝓝 1) := by simpa using few.const_sub 1
  have remaining : ∀ᶠ n : ℕ in atTop, (n * (1 - ⌊c * √n⌋₊ / n) : ℝ) = (n - ⌊c * √n⌋₊ : ℕ) := by
    filter_upwards [few.eventually_lt_const one_pos, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0]
      with n lt pos
    rw [Nat.cast_sub (Nat.cast_lt.1 ((div_lt_one pos).1 lt)).le, mul_sub, mul_one, mul_div_cancel₀ _ pos.ne']
  refine ⟨tendsto_natCast_atTop_iff.1 ((tendsto_natCast_atTop_atTop.atTop_mul_pos one_pos most).congr' remaining), ?_⟩
  have limit := ratio.div most.sqrt (by simp)
  rw [sqrt_one, div_one] at limit
  exact limit.congr' (remaining.mono fun n h => by simp only [← h, sqrt_mul n.cast_nonneg, Pi.div_apply, div_div])

end AdaptiveCoinFlipping
