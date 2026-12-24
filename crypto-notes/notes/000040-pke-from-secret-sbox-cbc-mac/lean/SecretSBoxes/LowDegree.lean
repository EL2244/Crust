import SecretSBoxes.Statements
import SecretSBoxes.LowDegree.Estimate
import SecretSBoxes.LowDegree.Moments
import SecretSBoxes.LowDegree.Tests
import SecretSBoxes.LowDegree.Walk
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Sums

/-!
# Tests of low degree fail (Theorem 3.1)

The proof is that of Section 10.

1. `sq_gap_le`: what a test can detect is bounded by the moments of `κ`, which measures how often two independent S-boxes
   give a message the same tag.
2. `abs_agreement_le` (Lemma 10.1): the difference of the two states takes a random walk, so `|κ| ≤ N ‖Δ‖ ^ r`.
3. `deviation_moments` (Lemma 10.2): for random S-boxes, `‖Δ‖` is about `1 / √N`, with an exponential tail.
4. `contribution_small`: so the moments are bounded by a geometric series with a polynomially small ratio.
-/

namespace SecretSBoxes
open Finset LowDegree Mac

/-- Lemmas 10.1 and 10.2 together: all the sets of `j` tags contribute at most `b_j ^ j`. -/
theorem LowDegree.moment_le_contribution : ∃ c > (0 : ℝ), ∀ r ≥ 1, ∀ w ≥ 2, ∀ M : ℕ, ∀ j ≥ 1,
    M.choose j * agreementMoment (unif (SBox w)) (fun S => tag (r := r) S) j ≤ contribution c r w M j ^ j := by
  obtain ⟨c, pos, moments⟩ := deviation_moments
  refine ⟨c, pos, fun r hr w hw M j hj => ?_⟩
  have walk (S T : SBox w) :
      agreement (tag (r := r) S) (tag T) ^ j ≤ (N w : ℝ) ^ j * (deviation S T).opNorm ^ (r * j) := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow, pow_mul, ← mul_pow, agreement, card_word]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_agreement_le S T hr) j
  have moment : agreementMoment (unif (SBox w)) (fun S => tag (r := r) S) j ≤
      (N w * (c * (√(w / N w) + r * j / N w)) ^ r) ^ j := by
    refine (Law.ex_mono _ fun S => Law.ex_mono _ (walk S)).trans ?_
    simp only [Law.ex_const_mul]
    rw [mul_pow (N w : ℝ), ← pow_mul, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (moments w hw (r * j) (Nat.mul_pos hr hj)) (by positivity)
  rw [contribution, mul_pow]
  exact (mul_le_mul_of_nonneg_left moment (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow M j) (by positivity))

theorem low_degree_tests_fail : LowDegreeTestsFail := by
  intro r ρ s pos few low
  have long : 2 ≤ r := by exact_mod_cast (by linarith : (2 : ℝ) ≤ r)
  obtain ⟨c, hc, moment⟩ := moment_le_contribution
  obtain ⟨γ, hγ, small⟩ := contribution_small hc long few low
  refine ⟨γ / 2, half_pos hγ, ?_⟩
  filter_upwards [small, Filter.eventually_ge_atTop 2] with w small hw
  intro M real ideal φ degree
  have ratio : (N w : ℝ) ^ (-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_N w) (by linarith)
  have series : ∑ j ∈ Icc 1 ⌊(N w : ℝ) ^ s⌋₊, M.choose j * agreementMoment (unif (SBox w)) (fun S => tag (r := r) S) j ≤
      (N w : ℝ) ^ (-γ) := calc
    _ ≤ ∑ j ∈ Icc 1 ⌊(N w : ℝ) ^ s⌋₊, contribution c r w M j ^ j :=
        sum_le_sum fun j hj => moment r (by omega) w hw M j (mem_Icc.1 hj).1
    _ ≤ ∑ j ∈ Icc 1 ⌊(N w : ℝ) ^ s⌋₊, ((N w : ℝ) ^ (-γ) / 2) ^ j :=
        sum_le_sum fun j hj => pow_le_pow_left₀ (by unfold contribution; positivity) (small j hj) j
    _ ≤ _ := (Real.sum_pow_le_two_mul_pow (by positivity) (by linarith) fun j hj => (mem_Icc.1 hj).1).trans_eq (by ring)
  calc |real.ex φ - ideal.ex φ| ≤ √(ideal.variance φ * (N w : ℝ) ^ (-γ)) :=
        Real.abs_le_sqrt ((sq_gap_le _ _ degree).trans (mul_le_mul_of_nonneg_left series (ideal.variance_nonneg φ)))
    _ = (N w : ℝ) ^ (-(γ / 2)) * √(ideal.variance φ) := by
        rw [mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show -γ * (1 / 2) = -(γ / 2) by ring]

end SecretSBoxes
