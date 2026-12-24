import LatticeGap.Simulation.Ratio
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Estimates
/-! # The smoothing theorem makes the ratio uniform (Lemma 11.1) -/
noncomputable section
namespace LatticeGap
open Filter Matrix Real

/-- The bound on the Fourier coefficients of a Gaussian vector of width `m √q / 0.99` from `L*`: the mass of `y + qL` at
the width `0.99 √q / m`, with an allowance for the error of the sampler. -/
def profile {n q : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (m : ℝ) (y : Fin n → ZMod q) : ℝ :=
  (1 + 2 ^ (-n / 10 : ℝ)) * classMass ((m ^ 2 / (0.99 ^ 2 * q)) • S) y

theorem rankSum_const_mul {n q : ℕ} [Fact q.Prime] (k : ℕ) (c : ℝ) (f : (Fin n → ZMod q) → ℝ) :
    rankSum k (fun y => c * f y) = c ^ (2 * k) * rankSum k f := by
  simp only [rankSum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Finset.mul_sum, mul_div_assoc, two_mul]

theorem rankSum_profile_le : ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], 2 ^ n ≤ q →
    ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → theta S ≤ 1 + 1 / 2 ^ n →
      rankSum (q := q) (side n) (profile S 1) ≤ 1 + 3 * 2 ^ (-n / 50 : ℝ) := by
  have negligible : ∀ᶠ n : ℕ in atTop, 4 * (side n : ℝ) * 2 ^ (-n / 10 : ℝ) ≤ 2 ^ (-n / 50 : ℝ) := by growth
  have small : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-n / 50 : ℝ) ≤ 1 := by growth
  filter_upwards [rankSum_classMass_le, negligible, small] with n smooth negligible small q _ large S hS mass
  have bound := smooth q large S hS mass
  unfold profile
  rw [rankSum_const_mul, one_pow, one_div]
  have ha : (0 : ℝ) ≤ 2 ^ (-n / 10 : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ 2 ^ (-n / 50 : ℝ) := by positivity
  generalize (2 : ℝ) ^ (-n / 10 : ℝ) = a at negligible ha
  generalize (2 : ℝ) ^ (-n / 50 : ℝ) = b at negligible small bound hb
  have nonneg : 0 ≤ 2 * (side n : ℝ) * a := by positivity
  have le_one : 2 * (side n : ℝ) * a ≤ 1 := by linarith only [negligible, small]
  have power : (1 + a) ^ (2 * side n) ≤ 1 + b :=
    calc (1 + a) ^ (2 * side n) ≤ exp (2 * side n * a) := mod_cast one_add_pow_le_exp_mul (by linarith only [ha]) _
      _ ≤ 1 + b := by
        linarith only [exp_le_one_add_add_sq le_one, mul_le_of_le_one_right nonneg le_one, negligible]
  calc _ ≤ (1 + a) ^ (2 * side n) * (1 + b) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ (1 + b) * (1 + b) := mul_le_mul_of_nonneg_right power (by positivity)
    _ ≤ _ := by linarith only [mul_le_of_le_one_right hb small]

/-- **Lemma 11.1.** If the width 1 smooths `L*`, then samples that are as well spread as Gaussian vectors of width
`√q / 0.99` have a uniform ratio. -/
theorem hasUniformRatio_of_isSpread : ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [Fact q.Prime], 2 ^ n ≤ q →
    ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → theta S ≤ 1 + 1 / 2 ^ n →
      ∀ (E : Type) [Fintype E] (μ : Law ((Fin n → ZMod q) × E)) (χ : Law E), IsSpread μ (profile S 1) χ →
        HasUniformRatio μ (side n) χ (2 ^ (-n / 55 : ℝ) / 2) := by
  have total : ∀ᶠ n : ℕ in atTop,
      (side n : ℝ) * (2 / √(2 ^ n)) + 3 * 2 ^ (-n / 50 : ℝ) ≤ 2 ^ (-n / 55 : ℝ) / 2 := by growth
  have small : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-n / 55 : ℝ) / 2 ≤ 1 := by growth
  filter_upwards [rankSum_profile_le, total, small, eventually_ge_atTop 1] with n smooth total small pos
  intro q _ large S hS mass E _ μ χ spread
  have enough : n ≤ side n := Nat.le_add_right _ _
  refine spread.hasUniformRatio (by omega) enough small
    (le_trans (add_le_add ?_ (sub_le_iff_le_add'.2 (smooth q large S hS mass))) total)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left two_pos.le (sqrt_pos.2 (by positivity))
    (sqrt_le_sqrt (by exact_mod_cast large))) (Nat.cast_nonneg _)

end LatticeGap
