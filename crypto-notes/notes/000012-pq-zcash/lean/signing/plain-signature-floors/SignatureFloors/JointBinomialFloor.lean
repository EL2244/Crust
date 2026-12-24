-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.BinomialFloorProof
import SignatureFloors.JointBinomialStatement
import SignatureFloors.CutScheme
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner

theorem binomial_floor_joint : BinomialFloorJoint := by
  obtain ⟨a, c, H⟩ := binomial_floor
  refine ⟨a, c, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc v q δ μ hb hv hq hj hα δ0 δ1 μ0 μ1 hM
  obtain ⟨f0⟩ := law_nonempty (Law.pi sc.μ)
  obtain ⟨T, A, h1, h2, h3⟩ := H X Y M R0 R SK PK S _ v q δ μ (sc.cut_bounds f0 q q v) hv hq hj
    (by simp only [Scheme.alpha, Scheme.cut_acc f0 hb]; exact hα) δ0 δ1 μ0 μ1 hM
  exact ⟨T, A, h1, h2, h3.trans_le (Scheme.cut_adv f0 hb A)⟩

open Real in
lemma perfect_num (c : ℕ) {q v : ℕ} {δ n : ℝ} (hv : 1 ≤ v) (hq : v ≤ q) (h2 : 2 ≤ q) (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 2)
    (hn : n = √(v * log (1 + q / v) * log q)) :
    (1 + q) * exp (1 + n) * P0 q (2 * q) v (1 / 2) δ (1 + n) ^ (c * kP (2 * q) v (1 / 2) (1 + n)) / δ ^ 2
      ≤ exp ((16 * (c + 18) * c + 4 : ℕ) * (n + log q)) / δ ^ 3 := by
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have z2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have x0 : (0 : ℝ) ≤ q / v := by positivity
  have a0 : 0 ≤ v * log (1 + q / v) := mul_nonneg (by positivity) (log_nonneg (by linarith))
  have a1 : v * log (1 + q / v) ≤ q := by
    have := log_le_sub_one_of_pos (show 0 < 1 + (q : ℝ) / v by positivity)
    calc _ ≤ v * ((q : ℝ) / v) := by gcongr; linarith
      _ = _ := by field_simp
  have b : log (1 + (2 * q : ℕ) / v) ≤ 2 * log (1 + q / v) := by
    have := log_le_log (show 0 < 1 + 2 * ((q : ℝ) / v) by positivity)
      (show _ ≤ (1 + (q : ℝ) / v) ^ 2 by nlinarith)
    rw [log_pow] at this
    push_cast at this ⊢; rwa [mul_div_assoc]
  have n0 : 0 ≤ n := hn ▸ sqrt_nonneg _
  have lz : 1 / 2 ≤ log q := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos z2)
  have lz' : log q ≤ q := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < q by linarith)]
  have nn : n * n = v * log (1 + q / v) * log q := hn ▸ mul_self_sqrt (mul_nonneg a0 (by linarith))
  have hk : (kP (2 * q) v (1 / 2) (1 + n) : ℝ) ≤ 16 * (v * log (1 + q / v) / (1 + n)) + 9 := by
    have b0 : 0 ≤ log (1 + (2 * q : ℕ) / v) := log_nonneg (le_add_of_nonneg_right (by positivity))
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    calc _ ≤ 4 / (1 / 2) * (v * (2 * log (1 + q / v)) / (1 + n) + 1) + 1 := by gcongr
      _ = _ := by ring
  have L0 : 0 ≤ log (1 / δ) := log_nonneg (by rw [one_le_div δ0]; linarith)
  have eL : exp (log (1 / δ)) = 1 / δ := exp_log (by positivity)
  have lQ : log (1 + q) ≤ q := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 1 + q by linarith)]
  have lQ0 : 0 ≤ log (1 + (q : ℝ)) := log_nonneg (by linarith)
  have cz : (c : ℝ) + 1 ≤ (q : ℝ) ^ c := by
    exact_mod_cast (Nat.lt_two_pow_self (n := c)).trans_le (Nat.pow_le_pow_left h2 c)
  unfold P0
  generalize kP (2 * q) v (1 / 2) (1 + n) = k at *
  generalize log (1 / δ) = D at *
  generalize v * log (1 + q / v) = a at *
  push_cast
  generalize (q : ℝ) = z at *
  have z0 : 0 < z := by linarith
  have nz : n ≤ z := by nlinarith
  have k1 : a / (1 + n) ≤ a := div_le_self a0 (by linarith)
  have k2 : a / (1 + n) * log z ≤ n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have k3 : k * log z ≤ 16 * (n + log z) := by nlinarith
  have z5 : (2 : ℝ) ^ 5 ≤ z ^ 5 := by gcongr
  have k6 : (k : ℝ) ≤ z ^ 6 := by nlinarith
  have z6 : 1 ≤ z ^ 6 := one_le_pow₀ (by linarith)
  have m1 : ((c * k : ℕ) : ℝ) + 1 ≤ z ^ c * z ^ 6 := by
    push_cast; nlinarith [mul_le_mul_of_nonneg_left k6 (show (0 : ℝ) ≤ c by positivity)]
  have m2 : ((c * k : ℕ) : ℝ) * log z ≤ c * (16 * (n + log z)) := by
    push_cast; rw [mul_assoc]; gcongr
  generalize c * k = m at *
  have hL : 1 + D ≤ z ^ c * z ^ 6 * exp (D / (m + 1)) := by
    have a := add_one_le_exp (D / (m + 1))
    have b : ((m : ℝ) + 1) * (D / (m + 1) + 1) = D + (m + 1) := by field_simp
    have d := mul_le_mul m1 a (by positivity) (by positivity)
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  have hP : 2 * z * k * (1 + n + log (1 + z) + D) / (1 / 2) ≤ z ^ (c + 18) * exp (D / (m + 1)) := by
    have z4 : (2 : ℝ) ^ 4 ≤ z ^ 4 := by gcongr
    calc _ ≤ 2 * z * z ^ 6 * (3 * z * (1 + D)) / (1 / 2) := by
          gcongr _ * ?_ * ?_ / _; nlinarith
      _ = 12 * z ^ 8 * (1 + D) := by ring
      _ ≤ z ^ 4 * z ^ 8 * (z ^ c * z ^ 6 * exp (D / (m + 1))) := by gcongr ?_ * _ * ?_; linarith
      _ = _ := by ring
  have hE : exp (D / (m + 1)) ^ m ≤ 1 / δ := by
    rw [← exp_nat_mul, ← eL, mul_div_assoc']
    exact exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)
  calc _ ≤ z ^ 2 * exp (1 + n) * (z ^ (c + 18) * exp (D / (m + 1))) ^ m / δ ^ 2 := by
        gcongr ?_ * _ * ?_ ^ _ / _; nlinarith
    _ ≤ z ^ 2 * exp (1 + n) * ((z ^ (c + 18)) ^ m * (1 / δ)) / δ ^ 2 := by rw [mul_pow]; gcongr
    _ = exp ((2 : ℕ) * log z + (1 + n) + ((c + 18) * m : ℕ) * log z) / δ ^ 3 := by
        rw [exp_add (_ + _), exp_add (_ * _), exp_nat_mul, exp_nat_mul, exp_log z0, pow_mul z]
        field_simp
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left m2 (show (0 : ℝ) ≤ c + 18 by positivity)
        push_cast; nlinarith

theorem perfectForgerCost : PerfectForgerCost := by
  obtain ⟨c, H⟩ := forger_bound_small_msg
  refine ⟨16 * (c + 18) * c + 4, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc v q δ hb hv hq h2 hα δ0 δ1 hM
  obtain ⟨f0⟩ := law_nonempty (Law.pi sc.μ)
  have b := perfect_num c hv hq h2 δ0 δ1 rfl
  obtain ⟨T, A, h1, h3, h4⟩ := H X Y M R0 R SK PK S _ q q v (2 * q) (1 / 2) δ _ (sc.cut_bounds f0 q q v) hv
    (by omega) (by norm_num) le_rfl δ0 δ1 (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (b.trans hM)
  rw [Scheme.cut_good f0 hb] at h4
  have := sc.pc_good (1 / 2)
  exact ⟨T, A, h1.trans b, h3, le_trans (by linarith) (h4.trans (Scheme.cut_adv f0 hb A))⟩
end PlainSigFloors
#print axioms PlainSigFloors.binomial_floor_joint
#print axioms PlainSigFloors.perfectForgerCost
