import ConstantDepthEncryption.AllPrimes.Parameters
import ConstantDepthEncryption.Security.Correlation
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.Logb

/-!
# Enough factors (Sections 3.2 and 9)

Eve's degree is a power of `ℓ` that we do not know ahead of time. But the number `k = H ^ C` of factors outgrows every power of
`ℓ`, because `C` tends to infinity. Then each term of her advantage is about `exp (-ℓ²)` or less.
-/

noncomputable section

namespace ConstantDepthEncryption

open Filter Real Shared

variable {p : ℕ}

theorem factors_outgrow {f : ℕ → ℕ} (_ : PolyBounded f) : ∀ᶠ ℓ in atTop, f ℓ ≤ arity ℓ ^ phaseCount ℓ := by growth

/-- With so many factors, polynomials of any degree `poly(ℓ)` have a negligible correlation with the count. -/
theorem correlation_negligible (pos : 0 < p) {D : ℕ → ℕ} (polynomial : PolyBounded D) :
    ∀ᶠ ℓ : ℕ in atTop, correlationBound p (arity ℓ ^ phaseCount ℓ) (D ℓ) ≤ p * exp (-ℓ ^ 2) := by
  filter_upwards [factors_outgrow (f := fun ℓ => ℓ ^ 2 * p ^ 2 * (101 * (D ℓ + 1) ^ 2)) (by fun_prop)] with ℓ many
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) p.cast_nonneg
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).2 many

private theorem div_two_pow_le {c : ℝ} (nonneg : 0 ≤ c) {ℓ k : ℕ} (large : 2 * ℓ ^ 2 ≤ k) : c / 2 ^ k ≤ c * exp (-ℓ ^ 2) := by
  have : exp (ℓ ^ 2) ≤ 2 ^ k :=
    calc exp (ℓ ^ 2) = exp 1 ^ ℓ ^ 2 := by rw [← exp_nat_mul]; simp
      _ ≤ (2 ^ 2) ^ ℓ ^ 2 := pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_three]) _
      _ ≤ 2 ^ k := by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two large
  rw [exp_neg, ← div_eq_mul_inv]
  gcongr

private theorem factor_le (c : ℕ) : ∀ᶠ ℓ in atTop, c + 2 * (executions ℓ ^ 2 + executions ℓ ^ 6) ≤ 2 ^ ℓ := by
  have room : ∀ᶠ ℓ in atTop, 5 * executions ℓ ^ 6 ≤ 2 ^ ℓ := by growth
  have grows : Tendsto executions atTop atTop := by growth
  filter_upwards [room, grows.eventually_gt_atTop c] with ℓ room many
  have := Nat.le_self_pow (n := 6) (by omega) (executions ℓ)
  have := Nat.pow_le_pow_right (n := executions ℓ) (by omega) (by omega : 2 ≤ 6)
  omega

/-- The left side is the bound of Proposition 7.4 for circuits of size `2 ^ R`, plus twice the distance of Lemma 8.3. -/
theorem advantage_negligible (pos : 0 < p) (d : ℕ) {R : ℕ → ℕ} (polynomial : PolyBounded R) (large : ∀ ℓ, ℓ ^ 2 ≤ R ℓ) :
    ∀ᶠ ℓ : ℕ in atTop,
      4 * p * correlationBound p (arity ℓ ^ phaseCount ℓ) (fieldDegree ℓ * (p - 1) * (3 * (p - 1) * R ℓ) ^ d) + 8 / 4 ^ R ℓ +
        2 * (executions ℓ ^ 2 / 2 ^ executions ℓ + executions ℓ ^ 6 * exp (-ℓ ^ 2)) ≤ 1 / 2 ^ (ℓ + 1) ^ 2 := by
  have field : PolyBounded fieldDegree := .of_eventually_le (g := fun ℓ => ℓ) .id (by growth)
  have many : ∀ᶠ ℓ in atTop, 2 * ℓ ^ 2 ≤ executions ℓ := by growth
  have : 0 < -log 2 + 1 := by linarith [log_two_lt_one]
  have small : ∀ᶠ ℓ : ℕ in atTop, 2 ^ ℓ * exp (-ℓ ^ 2) ≤ 1 / 2 ^ (ℓ + 1) ^ 2 := by growth
  filter_upwards [correlation_negligible pos (D := fun ℓ => fieldDegree ℓ * (p - 1) * (3 * (p - 1) * R ℓ) ^ d) (by fun_prop),
    many, factor_le (4 * p * p + 8), small] with ℓ correlation many factor small
  have approximation : (8 / 4 ^ R ℓ : ℝ) ≤ 8 * exp (-ℓ ^ 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact div_two_pow_le (by norm_num) (Nat.mul_le_mul_left 2 (large ℓ))
  have rounding := div_two_pow_le (sq_nonneg (executions ℓ : ℝ)) many
  calc _ ≤ 4 * p * (p * exp (-ℓ ^ 2)) + 8 * exp (-ℓ ^ 2) +
          2 * (executions ℓ ^ 2 * exp (-ℓ ^ 2) + executions ℓ ^ 6 * exp (-ℓ ^ 2)) := by gcongr 4 * p * ?_ + ?_ + 2 * (?_ + _)
    _ = (4 * p * p + 8 + 2 * (executions ℓ ^ 2 + executions ℓ ^ 6)) * exp (-ℓ ^ 2) := by ring
    _ ≤ 2 ^ ℓ * exp (-ℓ ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast factor) (exp_pos _).le
    _ ≤ _ := small

end ConstantDepthEncryption
