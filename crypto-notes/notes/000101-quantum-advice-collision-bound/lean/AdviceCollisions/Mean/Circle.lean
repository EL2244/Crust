import AdviceCollisions.Mean.Extrapolation
import AdviceCollisions.Mean.Keeping

/-!
# Using each value at most once, by inclusion and exclusion (Lemma 6.16, Step 3)

The dial `Λ_ξ` has at most one cluster with each value, while the memory estimate needs independent clusters. Two clusters with the
same value have the effect of one cluster of twice the size, so we cancel them by mixing in such clusters with a negative weight.
Clusters of three times the size correct the next error, and so on. The weights are those of a geometric distribution with the
ratio `z = 1 / (1 - ξ)`.
-/

noncomputable section
namespace AdviceCollisions
open Finset Filter Topology CollisionMemory
variable {X Γ : Type}

/-- The geometric distribution with the ratio `z` on the multiples of the sizes `unit y`. It is cut off after `k` terms, and the
remaining weight goes back to the smallest size. -/
def geometricMixture {z : ℂ} (small : ‖z‖ ≤ 1 / 29) (unit : Γ → ℝ) (between : ∀ y, 0 < unit y ∧ unit y ≤ 1) (k : ℕ) :
    ComplexMixture Γ (Option (Fin k)) where
  weight m := m.elim (z ^ k) fun m => (1 - z) * z ^ m.val
  size y m := m.elim (unit y) fun m => (m.val + 1) * unit y
  sum_weight := by
    simp only [Fintype.sum_option, Option.elim, ← mul_sum, Fin.sum_univ_eq_sum_range (z ^ ·)]
    linear_combination -geom_sum_mul z k
  size_pos y m := by
    cases m
    exacts [(between y).1, mul_pos (by positivity) (between y).1]
  light y := by
    have step : Real.exp (unit y / 5) ≤ 5 / 4 := (Real.exp_le_exp.2 (by linarith [(between y).2])).trans
      ((Real.exp_bound_div_one_sub_of_interval (x := 1 / 5) (by norm_num) (by norm_num)).trans (by norm_num))
    have first : ‖1 - z‖ ≤ 30 / 29 := (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
    simp only [Fintype.sum_option, Option.elim, norm_mul, norm_pow]
    calc _ ≤ (1 / 29 * (5 / 4)) ^ k * (5 / 4) + ∑ m : Fin k, 30 / 29 * (1 / 29 : ℝ) ^ m.val * (5 / 4) ^ (m.val + 1) := by
          refine add_le_add (by gcongr; linarith) (sum_le_sum fun m _ => ?_)
          rw [mul_div_assoc, ← Nat.cast_succ, Real.exp_nat_mul]
          gcongr
      _ = (1 / 29 * (5 / 4)) ^ k * (5 / 4) + 30 / 29 * (5 / 4) * ∑ m ∈ range k, (1 / 29 * (5 / 4) : ℝ) ^ m := by
          rw [mul_sum, sum_range]
          exact congrArg _ (sum_congr rfl fun m _ => by rw [mul_pow, pow_succ]; ac_rfl)
      _ ≤ 3 / 2 := by
          linarith [geom_sum_mul (1 / 29 * (5 / 4) : ℝ) k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 29 * (5 / 4)) k]

/-- For one value with the rate `r`, the exponent of the geometric mixture is the series for the logarithm of `ϑ_ξ`. -/
theorem tendsto_geometric_exponent {ξ z r t σ : ℂ} (ne : ξ ≠ 0) (ratio : z * (1 - ξ) = 1) (small : ‖z‖ ≤ 1 / 29)
    (near : ‖ξ * (r * σ)‖ ≤ 1 / 2) (size : r ≠ 0 → t = r * ξ) :
    ∃ limit, Complex.exp limit = 1 + (Complex.exp (ξ * (r * σ)) - 1) / ξ ∧ Tendsto
      (fun k => r * z ^ k * expSlope t σ + ∑ m : Fin k, r * ((1 - z) * z ^ m.val) * expSlope ((m.val + 1) * t) σ)
      atTop (𝓝 limit) := by
  have ϱ_le : ‖Complex.exp (ξ * (r * σ))‖ ≤ 2 := (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.2 near).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)))
  have slope (m : ℕ) : r * expSlope ((m + 1) * t) σ = (Complex.exp (ξ * (r * σ)) ^ (m + 1) - 1) / (m + 1) / ξ := by
    by_cases zero : r = 0
    · simp [zero]
    have succ : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [size zero, expSlope, ite_eq_right (mul_ne_zero succ (mul_ne_zero zero ne)), ← Complex.exp_nat_mul,
      show (m + 1 : ℕ) * (ξ * (r * σ)) = (m + 1) * (r * ξ) * σ by push_cast; ring]
    generalize Complex.exp _ = e
    field_simp
  generalize Complex.exp (ξ * (r * σ)) = ϱ at ϱ_le slope ⊢
  have first : 1 - z = -z * ξ := by linear_combination -ratio
  have term (m : ℕ) : r * ((1 - z) * z ^ m) * expSlope ((m + 1) * t) σ = z ^ (m + 1) / (m + 1) - (z * ϱ) ^ (m + 1) / (m + 1) := by
    rw [mul_right_comm, slope, first]
    linear_combination -(ϱ ^ (m + 1) - 1) / (m + 1) * z ^ (m + 1) * mul_inv_cancel₀ ne
  have inside : ‖z‖ < 1 := by linarith
  have inside' : ‖z * ϱ‖ < 1 := (norm_mul_le_of_le small ϱ_le).trans_lt (by norm_num)
  have nonzero {w : ℂ} (h : ‖w‖ < 1) : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one h).ne_zero
  refine ⟨Complex.log (1 - z * ϱ) - Complex.log (1 - z), ?_, ?_⟩
  · rw [Complex.exp_sub, Complex.exp_log (nonzero inside'), Complex.exp_log (nonzero inside), div_eq_iff (nonzero inside), add_mul]
    nth_rw 2 [first]
    linear_combination z * (ϱ - 1) * mul_inv_cancel₀ ne
  · have rest := tendsto_pow_atTop_nhds_zero_of_norm_lt_one inside
    have series := (Complex.hasSum_taylorSeries_neg_log' inside).sub (Complex.hasSum_taylorSeries_neg_log' inside')
    have total := ((rest.const_mul r).mul_const (expSlope t σ)).add series.tendsto_sum_nat
    rw [mul_zero, zero_mul, zero_add, neg_sub_neg] at total
    simpa only [term, sum_range] using total

variable [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] {c : Clusters Γ} {φ : (X → Γ) → ℂ}

/-- **A bound for all mixtures is a bound for `Λ_ξ`,** if `ξ` is large, but small enough that a cluster is unlikely to meet the `T`
positions of a character. The setting is `θ² = ξ / N`. -/
theorem BoundedOnMixtures.norm_dialMean_le {N C : ℝ} {T : ℕ} {ξ : ℂ} (bounded : BoundedOnMixtures c φ (6 * (‖ξ‖ / N)) C)
    (N_pos : 0 < N) (rates : ∀ y, c.rate y ≤ 1 / N) (degree : ∀ a, hat φ a ≠ 0 → ∀ y, (exposed a y).card ≤ T)
    (large : 30 ≤ ‖ξ‖) (sparse : ‖ξ‖ / N * T ≤ 1 / 2) : ‖dialMean c ξ φ‖ ≤ C := by
  have ne : ξ ≠ 0 := norm_pos_iff.1 (by linarith)
  have far : 29 ≤ ‖1 - ξ‖ := by linarith [norm_sub_norm_le ξ 1, norm_sub_rev ξ 1, norm_one (α := ℂ)]
  have small : ‖1 / (1 - ξ)‖ ≤ 1 / 29 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) far
  -- A kept value is written at `ξ` times its rate, so its cluster has the size `N * c.rate y`.
  let unit (y : Γ) : ℝ := if c.rate y = 0 then 1 else N * c.rate y
  have between (y : Γ) : 0 < unit y ∧ unit y ≤ 1 := by
    unfold unit
    split_ifs with zero
    exacts [by norm_num, ⟨mul_pos N_pos ((c.rate_nonneg y).lt_of_ne' zero), (le_div_iff₀' N_pos).1 (rates y)⟩]
  rw [← Complex.norm_of_nonneg N_pos.le, ← norm_div] at bounded
  refine le_of_tendsto' (x := atTop) (Tendsto.norm ?_) fun k => bounded.extrapolate (geometricMixture small unit between k)
  rw [dialMean_eq c ne]
  refine tendsto_finsetSum _ fun a _ => ?_
  by_cases occurs : hat φ a = 0
  · simpa only [occurs, zero_mul] using tendsto_const_nhds
  have near (y : Γ) : ‖ξ * (c.rate y * -(exposed a y).card)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_of_nonneg (c.rate_nonneg y)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (rates y) (Nat.cast_le.2 (degree a occurs y)) (Nat.cast_nonneg _)
      (by positivity)) (norm_nonneg ξ)).trans (le_of_eq_of_le (by ring) sparse)
  have size (y : Γ) (h : (c.rate y : ℂ) ≠ 0) : unit y * (ξ / N) = c.rate y * ξ := by
    have : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 N_pos.ne'
    simp only [unit, ite_eq_right (Complex.ofReal_ne_zero.1 h), Complex.ofReal_mul]
    field_simp
  choose limit value tends using fun y => tendsto_geometric_exponent ne
    (div_mul_cancel₀ 1 (norm_pos_iff.1 (by linarith))) small (near y) (size y)
  simp only [← value, ← Complex.exp_sum]
  refine (((Complex.continuous_exp.tendsto _).comp (tendsto_finsetSum _ fun y _ => (tends y).congr fun k => ?_)).const_mul
    _).const_mul _
  simp only [geometricMixture, Fintype.sum_option, Option.elim]
  push_cast
  simp only [mul_assoc]

end AdviceCollisions
