import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sampling
import Shared.Cryptography.Noise.Sanity
import Shared.Cryptography.OneWay.Sources
import Shared.Cryptography.Spaces

/-!
# LPN gives a one-way function

We round the rate up to a constant that can be sampled. With linearly many equations, an instance is then far from
uniform and yet looks uniform.
-/

noncomputable section
namespace Cryptography
open Complexity Filter Real Shared

variable {L : Level} [L.IsStandard] {η : ℕ → ℝ} {η₀ : ℝ}

theorem DecisionLPN.oneWayFunctionExists (h : DecisionLPN L η) (half : η₀ < 1 / 2) (low : ∀ᶠ k in atTop, η k ≤ η₀) :
    OneWayFunctionExists L := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (sub_pos.2 half) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, r0, gap, noise⟩ : ∃ r : ℝ, 0 ≤ r ∧ r + 2 * (1 / 2 ^ (t + 2)) = 1 / 2 ∧ PSample enc fun _ : ℕ => bernoulliBit r := by
    refine ⟨_, by positivity, ?_, psample_dyadic (PTime.btime (.const (2 ^ t - 1))) (.const (t + 1))⟩
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    field_simp
    ring
  have unit : (0 : ℝ) < 1 / 2 ^ (t + 2) := by positivity
  have quarter : (1 / 2 : ℝ) ^ t = 4 * (1 / 2 ^ (t + 2)) := by rw [one_div_pow]; field_simp; ring
  have rounded : DecisionLPN L fun _ => r := h.more_noise (low.mono fun _ le => ⟨by linarith, by linarith⟩)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c * (1 / 2 ^ (t + 2) : ℝ) ^ 2 = 1 := ⟨(2 ^ (t + 2)) ^ 2, by push_cast; field_simp⟩
  refine .of_far (μ := fun k => (lpn k (c * (k + 1)) r).sample) (ν := fun _ => unif _) ?_ (by efficient) (.const 2)
    (.of_forall fun k => ⟨two_pos, le_trans ?_ (lpn_far r0 unit.le gap.le)⟩) ?_
  · simp only [NoisyEquations.sample_eq, lpn]
    efficient
  · have large : (2 : ℝ) ^ (k + 2) ≤ exp (2 * (c * (k + 1) : ℕ) * (1 / 2 ^ (t + 2)) ^ 2) := by
      refine (pow_le_pow_left₀ two_pos.le (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) _).trans ?_
      rw [← exp_nat_mul, exp_le_exp]
      push_cast
      nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [le_sub_comm, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), Nat.cast_ofNat]
    rw [pow_add] at large
    linarith [one_le_pow₀ (n := k) (one_le_two : (1 : ℝ) ≤ 2)]
  · simp only [← unif_prod_unif]
    exact rounded.samples ((PolyBounded.const c).mul (PolyBounded.id.add (.const 1)))

theorem SearchLPN.oneWayFunctionExists (h : SearchLPN L η) (half : η₀ < 1 / 2) (low : ∀ᶠ k in atTop, η k ≤ η₀) :
    OneWayFunctionExists L := h.decision.oneWayFunctionExists half low

end Cryptography
