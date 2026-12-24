import Shared.LinearAlgebra.Growth
import Shared.Cryptography.Noise.UniformMatrices
import RandomShortening.LPN.Equivalence

/-!
# LPN at a low noise rate

If `k` samples are free of errors, linear algebra finds the secret.
-/

namespace RandomShortening

open Complexity Cryptography Filter Matrix Real Shared
open Cryptography.Noise (generalizedInverse generalizedInverse_mulVec hasCirc_generalizedInverse)

/-- Gaussian elimination on `k` samples succeeds if they are free of errors and their rows form a basis. -/
theorem solvesLPN_by_elimination {k : ℕ} {μ : ℝ} (nonneg : 0 ≤ μ) (le_one : μ ≤ 1) :
    SolvesLPN k k μ (23 * k ^ 5) ((1 - μ) ^ k / 4) := by
  refine ⟨fun s => generalizedInverse s.1 *ᵥ s.2, ?_, ?_⟩
  · have invert : HasCirc (fun x : F2 => x⁻¹) 1 := IsProj.op (fun x _ => x⁻¹) IsProj.id IsProj.id
    have inverse := (hasCirc_generalizedInverse (ι := Fin k) (κ := Fin k) ringCirc_F2 invert (Fintype.card_fin k).le
      (Fintype.card_fin k).le).comp_proj (IsProj.id (α := Matrix (Fin k) (Fin k) F2 × Str k)).fst
    refine (ringCirc_F2.mulVec inverse (IsProj.id.snd.hasCirc (s := 0))).mono ?_
    simp only [Fintype.card_fin]
    rcases k.eq_zero_or_pos with rfl | pos
    · simp
    · linarith [Nat.pow_le_pow_right pos (by decide : 2 ≤ 5)]
  · have clean : (bernoulliBits (Fin k) μ).mass 0 = (1 - μ) ^ k := by simp [mass_bernoulli nonneg le_one]
    simp only [NoisyEquations.planted, lpn, Law.pr_bind, Law.pr_map]
    calc (1 - μ) ^ k / 4 ≤ (unif (Matrix (Fin k) (Fin k) F2)).pr IsUnit * (1 - μ) ^ k := by
          have := pow_nonneg (sub_nonneg.2 le_one) k
          nlinarith [quarter_lt_pr_isUnit (n := Fin k) (K := F2)]
      _ ≤ _ := by
          rw [Law.pr, ← Law.ex_mul_const]
          refine Law.ex_mono _ fun A => ?_
          split_ifs with unit
          · rw [one_mul, ← clean]
            refine Law.const_le_ex _ fun s => Law.mass_le_pr _ ?_
            rw [add_zero]
            exact generalizedInverse_mulVec
              (fun s zero => mulVec_injective_of_isUnit unit (zero.trans (mulVec_zero A).symm)) s
          · rw [zero_mul]
            exact Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

/-- At the rate `polylog(k) / k`, this happens with inverse quasi-polynomial probability. -/
theorem lowNoiseIsEasy : LowNoiseIsEasy := by
  intro μ c low
  refine ⟨fun k => 23 * k ^ 5 + k + 4 * 8 ^ Nat.clog 2 k ^ c, by fun_prop, ?_⟩
  filter_upwards [low, (by growth : ∀ᶠ k : ℕ in atTop, logb 2 k ^ c / k ≤ 1 / 2), eventually_gt_atTop 0]
    with k ⟨nonneg, low⟩ half pos
  have half := low.trans half
  refine ⟨by omega, k, by omega, (solvesLPN_by_elimination nonneg (by linarith)).mono le_rfl (by omega) ?_⟩
  have errors : μ k * k ≤ (Nat.clog 2 k ^ c : ℕ) := by
    rw [Nat.cast_pow]
    exact ((le_div_iff₀ (Nat.cast_pos.2 pos)).1 low).trans
      (pow_le_pow_left₀ (logb_nonneg one_lt_two (Nat.one_le_cast.2 pos)) (logb_le_clog_two k) c)
  generalize Nat.clog 2 k ^ c = t at errors
  have one : 1 ≤ (1 - μ k) * exp (2 * μ k) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (2 * μ k)) (by linarith : 0 ≤ 1 - μ k)]
  have eight : exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have all : exp (2 * μ k) ^ k ≤ 8 ^ t :=
    calc _ = exp (k * (2 * μ k)) := (exp_nat_mul ..).symm
      _ ≤ exp (t * 2) := exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [exp_nat_mul]; gcongr
  have clean : 1 ≤ (1 - μ k) ^ k * 8 ^ t :=
    ((one_le_pow₀ one).trans_eq (mul_pow ..)).trans (mul_le_mul_of_nonneg_left all (pow_nonneg (by linarith) k))
  rw [div_le_div_iff₀ (by positivity) four_pos]
  push_cast
  nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - μ k) k, mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - μ k) k)
    (by positivity : (0 : ℝ) ≤ 23 * k ^ 5 + k)]

end RandomShortening
