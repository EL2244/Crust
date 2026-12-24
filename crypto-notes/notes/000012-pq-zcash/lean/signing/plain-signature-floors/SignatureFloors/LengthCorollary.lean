-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.GoodWorldLengthForger
import SignatureFloors.LengthStatements
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
lemma Scheme.lc_good (sc : Scheme X Y M R0 R SK PK S) (η : ℝ) :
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

lemma lc_par (c0 : ℕ) {Q0 q : ℕ} {lam x y L : ℝ} (h2 : 2 ≤ q) (hL : (2 : ℝ) ^ L = q) (L1 : 1 ≤ L)
    (l1 : lam ≤ q) (l2 : (2816 * (c0 + 1) : ℕ) * L ≤ lam) (y0 : 0 ≤ y)
    (hy : 2 ^ y * ((1 + Q0) * (q : ℝ) ^ (2816 * (c0 + 1))) = 2 ^ x) (hx : x ≤ lam / 4 - 1) :
    ∃ k J : ℕ, 2 ≤ k ∧ 1 ≤ J ∧ 16 ≤ lam ∧
      1 / (2816 * (c0 + 1) : ℕ) * lam * y * (lam / 2 - 2 * x) / L ^ 2 ≤ J * k * (lam / 2 - 2 * x - 1) ∧
      (1 + Q0) * (RL q J (1 / 4) : ℝ) ^ J ≤ 2 ^ x ∧
      (1 + Q0) * RL q J (1 / 4) ^ J * PL Q0 q k J (lam / 2 - 2 * x - 1) (1 / 4) (1 / 4) ^ c0 ≤ 2 ^ x ∧
      PL Q0 q k J (lam / 2 - 2 * x - 1) (1 / 4) (1 / 4) ^ (c0 * k) ≤ 2 ^ (lam / 8) := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have q1 : (1 : ℝ) ≤ q := by linarith
  have c00 : (0 : ℝ) ≤ c0 := by positivity
  push_cast at l2 ⊢
  have cL : 1 ≤ ((c0 : ℝ) + 1) * L := by nlinarith
  have l16 : 16 ≤ lam := by linarith
  have Q1 : (1 : ℝ) ≤ 1 + Q0 := le_add_of_nonneg_right (by positivity)
  have y1 : (1 : ℝ) ≤ 2 ^ y := one_le_rpow (by norm_num) y0
  have w1 : (1 : ℝ) ≤ (q : ℝ) ^ (2816 * (c0 + 1)) := one_le_pow₀ q1
  have yx : y ≤ x := (rpow_le_rpow_left_iff (x := 2) (by norm_num)).1 (by
    rw [← hy]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le Q1 w1))
  have lQ : log (1 + Q0) ≤ x := by
    have a : (1 + Q0 : ℝ) ≤ 2 ^ x := by
      rw [← hy]
      exact (le_mul_of_one_le_right (by positivity) w1).trans (le_mul_of_one_le_left (by positivity) y1)
    have b := log_le_log (by positivity) a
    rw [log_rpow two_pos] at b
    nlinarith [log_two_lt_d9]
  have lQ0 := log_nonneg Q1
  have k0' : 2 ≤ lam / (64 * ((c0 + 1) * L)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have k1 := Nat.floor_le (zero_le_two.trans k0')
  have k2 := Nat.lt_floor_add_one (lam / (64 * ((c0 + 1) * L)))
  have k3 : 2 ≤ ⌊lam / (64 * ((c0 + 1) * L))⌋₊ := Nat.le_floor (by exact_mod_cast k0')
  generalize ⌊lam / (64 * ((c0 + 1) * L))⌋₊ = k at k1 k2 k3
  have j1 := Nat.floor_le (show 0 ≤ y / (11 * L) by positivity)
  have j2 := Nat.lt_floor_add_one (y / (11 * L))
  generalize ⌊y / (11 * L)⌋₊ = j at j1 j2
  have kq : (k : ℝ) ≤ q := k1.trans ((div_le_self (by linarith) (by linarith)).trans l1)
  have jq : ((j + 1 : ℕ) : ℝ) ≤ q := by
    have := div_le_self y0 (show 1 ≤ 11 * L by linarith); push_cast; linarith
  have hP : PL Q0 q k (j + 1) (lam / 2 - 2 * x - 1) (1 / 4) (1 / 4) ≤ (q : ℝ) ^ 8 := by
    unfold PL
    calc _ ≤ (q : ℝ) * q * q * q / (1 / 4 * (1 / 4)) := by
          have z0 : 0 ≤ lam / 2 - 2 * x - 1 + log (1 + Q0) := add_nonneg (by linarith only [hx]) lQ0
          have z1 : lam / 2 - 2 * x - 1 + log (1 + Q0) ≤ q := by linarith only [lQ, y0, yx, l1, l16]
          gcongr _ * ?_ * ?_ * ?_ / _
      _ = 2 ^ 4 * q ^ 4 := by ring
      _ ≤ q ^ 4 * q ^ 4 := by gcongr
      _ = _ := by ring
  have P0 : 0 ≤ PL Q0 q k (j + 1) (lam / 2 - 2 * x - 1) (1 / 4) (1 / 4) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hR : (RL q (j + 1) (1 / 4) : ℝ) ≤ q ^ 11 := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ 64 * (q : ℝ) * (j + 1 : ℕ) / (1 / 4) by positivity)
    have b := mul_le_mul_of_nonneg_left jq (show (0 : ℝ) ≤ q by positivity)
    rw [RL, Nat.cast_add, Nat.cast_one]
    calc _ ≤ (2 : ℝ) ^ 9 * q ^ 2 := by nlinarith
      _ ≤ q ^ 9 * q ^ 2 := by gcongr
      _ = _ := by ring
  have hRJ : (RL q (j + 1) (1 / 4) : ℝ) ^ (j + 1) ≤ 2 ^ y * q ^ 11 := by
    refine (pow_le_pow_left₀ (by positivity) hR _).trans ?_
    rw [pow_succ (n := j)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← pow_mul, ← hL, ← rpow_natCast, ← rpow_mul (by norm_num)]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ (by positivity)] at j1
    push_cast; linarith
  have top : (1 + Q0) * (RL q (j + 1) (1 / 4) : ℝ) ^ (j + 1) * ((q : ℝ) ^ 8) ^ c0 ≤ 2 ^ x := by
    calc _ ≤ (1 + Q0) * (2 ^ y * q ^ 11) * ((q : ℝ) ^ 8) ^ c0 := by gcongr
      _ = 2 ^ y * ((1 + Q0) * (q : ℝ) ^ (8 * c0 + 11)) := by ring
      _ ≤ _ := by
          rw [← hy]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ q1 (by omega)) (by positivity)) (by positivity)
  refine ⟨k, j + 1, k3, by omega, l16, ?_, le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ q1))) top, le_trans (by gcongr) top, ?_⟩
  · calc _ = y / (11 * L) * (lam / (64 * ((c0 + 1) * L)) / 2) * ((lam / 2 - 2 * x) / 2) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul (by push_cast; linarith) (by linarith) (by linarith)
          (by positivity)) (by linarith) (by linarith) (by positivity)
  · refine (pow_le_pow_left₀ P0 hP _).trans ?_
    rw [← pow_mul, ← hL, ← rpow_natCast, ← rpow_mul (by norm_num)]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ (by positivity)] at k1
    have : (0 : ℝ) ≤ k * L := by positivity
    push_cast; linarith

end PlainSigFloors
