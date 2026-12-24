-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.ForgerStatements
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import SignatureFloors.InvariantBoundsLemmas
import SignatureFloors.CamouflagePath
import SignatureFloors.PolyForgerAssembly
open scoped Classical
noncomputable section
namespace PlainSigFloors
open Real

section
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
lemma Scheme.pc_good (sc : Scheme X Y M R0 R SK PK S) (η : ℝ) :
    sc.alpha - η ≤ (1 - η) * sc.prGoodWorld η := by
  have : (sc.EW fun r f => (sc.rho.E fun ρ => ind (sc.Acc r f ρ f)) - η)
      ≤ sc.EW fun r f => (1 - η) * ind (η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)) := by
    refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
    beta_reduce
    have a := sc.rho.E_le fun ρ => ind_le_one (sc.Acc r f ρ f)
    by_cases g : η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)
    · rw [ind_pos g]; linarith
    · rw [ind_neg g]; linarith [not_le.1 g]
  simpa only [Scheme.EW, Scheme.alpha, Scheme.prGoodWorld, Law.E_sub, Law.E_mul, Law.E_const] using this
end

lemma pc_k {q v : ℕ} {η Λ l : ℝ} (hv : 1 ≤ v) (η0 : 0 < η) (Λ0 : 0 < Λ) (hl : log (1 + q) ≤ l) :
    (kP q v η Λ : ℝ) ≤ 4 / η * (v * l / Λ + 1) + 1 := by
  have l0 : 0 ≤ log (1 + q / v) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have l1 : log (1 + q / v) ≤ l := le_trans (log_le_log (by positivity)
    (by linarith [div_le_self (show (0 : ℝ) ≤ q by positivity) v1])) hl
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  gcongr

lemma pc_2 (c0 : ℕ) {Q0 q v : ℕ} {lam x G : ℝ} (hv : 1 ≤ v) (hq : v ≤ q) (h2 : 2 ≤ q) (x0 : 0 < x)
    (l1 : lam ≤ q) (l2 : (5096 * c0 + 16 : ℕ) * logb 2 q ≤ lam)
    (hG : 2 ^ x * ((1 + Q0) * (q : ℝ) ^ (5096 * c0 + 16)) = G) (hG2 : G ≤ 2 ^ (lam / 2))
    (hx : (5096 * c0 + 16 : ℕ) * (v * logb 2 q ^ 2) ≤ lam * x) :
    (1 + Q0) * exp (x * log 2 + 1) * PP Q0 q v (1 / 4) (1 / 4) (x * log 2 + 1) ^ c0 ≤ G ∧
    (1 + Q0) * exp (x * log 2 + 1) ≤ G ∧ 16 ≤ lam ∧
    PP Q0 q v (1 / 4) (1 / 4) (x * log 2 + 1) ^ (c0 * kP q v (1 / 4) (x * log 2 + 1))
      ≤ 2 ^ (lam / 8) := by
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have vq : (v : ℝ) ≤ q := by exact_mod_cast hq
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have q1 : (1 : ℝ) ≤ q := by linarith
  have g2 := log_two_gt_d9
  have g3 := log_two_lt_d9
  have g0 : 0 < log 2 := by linarith
  have e1 : (2 : ℝ) ^ logb 2 q = q := rpow_logb two_pos (by norm_num) (by linarith)
  have e2 : log q = logb 2 q * log 2 := by rw [logb]; field_simp
  have b1 : 1 ≤ logb 2 q := by rw [logb, one_le_div g0]; exact log_le_log two_pos q2
  generalize logb 2 q = l at *
  have c0' : (0 : ℝ) ≤ c0 := by positivity
  push_cast at l2 hx
  have l16 : 16 ≤ lam := by nlinarith
  have xl : 0 < x * log 2 := by positivity
  have ex : exp (x * log 2 + 1) ≤ 2 ^ x * q ^ 2 := by
    rw [exp_add, rpow_def_of_pos two_pos, mul_comm (log 2)]
    gcongr; nlinarith [exp_one_lt_d9]
  have lQ0 : 0 ≤ log (1 + (Q0 : ℝ)) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have hL : x * log 2 + 1 + log (1 + Q0) ≤ q := by
    have a : (2 : ℝ) ^ x * (1 + Q0) ≤ 2 ^ (lam / 2) := by
      refine le_trans ?_ hG2
      rw [← hG]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (one_le_pow₀ q1))
        (by positivity)
    have b := log_le_log (by positivity) a
    rw [log_mul (by positivity) (by positivity), log_rpow two_pos, log_rpow two_pos] at b
    nlinarith
  have k1 := pc_k (q := q) (η := 1 / 4) (Λ := x * log 2 + 1) (l := q) hv (by norm_num) (by positivity)
    (by linarith [log_le_sub_one_of_pos (show 0 < 1 + (q : ℝ) by positivity)])
  have k2 := pc_k (q := q) (η := 1 / 4) (Λ := x * log 2 + 1) (l := 2 * (l * log 2)) hv (by norm_num)
    (by positivity) (by
      rw [← e2]
      have := log_le_log (show 0 < 1 + (q : ℝ) by positivity) (show 1 + (q : ℝ) ≤ q ^ 2 by nlinarith)
      rw [log_pow] at this; exact_mod_cast this)
  unfold PP
  generalize kP q v (1 / 4) (x * log 2 + 1) = k at *
  have k3 : (k : ℝ) ≤ 32 * q ^ 2 := by
    have : (v : ℝ) * q / (x * log 2 + 1) ≤ v * q := div_le_self (by positivity) (by linarith)
    nlinarith
  have k4 : (k : ℝ) ≤ 32 * (v * l / x) + 17 := by
    have : (v : ℝ) * (2 * (l * log 2)) / (x * log 2 + 1) ≤ 2 * (v * l / x) := by
      calc _ ≤ (v : ℝ) * (2 * (l * log 2)) / (x * log 2) := by gcongr; linarith
        _ = _ := by field_simp
    linarith
  have k5 : (5096 * c0 + 16) * (k * l) ≤ 49 * lam := by
    have a : (5096 * c0 + 16) * (v * l / x * l) ≤ lam := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ x0]; linarith
    have b := mul_le_mul_of_nonneg_left k4 (show 0 ≤ (5096 * c0 + 16) * l by positivity)
    linarith
  have hP : q * k * (x * log 2 + 1 + log (1 + Q0)) / (1 / 4 * (1 / 4)) ≤ (q : ℝ) ^ 13 := by
    calc _ ≤ (q : ℝ) * (32 * q ^ 2) * q / (1 / 4 * (1 / 4)) := by gcongr
      _ = 2 ^ 9 * q ^ 4 := by ring
      _ ≤ q ^ 9 * q ^ 4 := by gcongr
      _ = _ := by ring
  have top : (1 + Q0) * exp (x * log 2 + 1) * ((q : ℝ) ^ 13) ^ c0 ≤ G := by
    calc _ ≤ (1 + Q0) * (2 ^ x * q ^ 2) * ((q : ℝ) ^ 13) ^ c0 := by gcongr
      _ = 2 ^ x * ((1 + Q0) * (q : ℝ) ^ (13 * c0 + 2)) := by ring
      _ ≤ _ := by
          rw [← hG]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ q1 (by omega)) (by positivity)) (by positivity)
  refine ⟨le_trans (by gcongr) top, le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ q1))) top, l16, ?_⟩
  calc _ ≤ ((q : ℝ) ^ 13) ^ (c0 * k) := by gcongr
    _ = 2 ^ (l * ((13 * (c0 * k) : ℕ) : ℝ)) := by
        rw [rpow_mul (by norm_num), e1, rpow_natCast, pow_mul (q : ℝ)]
    _ ≤ _ := by
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (0 : ℝ) ≤ k * l := by positivity
        push_cast; linarith

end PlainSigFloors
