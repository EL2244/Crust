-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldForgerAssembly
import Mathlib.Data.Nat.Choose.Bounds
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

lemma wc_1 (c : ℕ) {q v : ℕ} {e : ℝ} (hv : 1 ≤ v) (hq : 2 * v ≤ q) (e0 : 0 < e) (e1 : e ≤ 1 / 2)
    (hc : (13 * c + 1) * √v ≤ v) : 1 ≤ 2 * √v * log (q ^ 2) ∧
    (1 + q) * exp (2 * √v * log (q ^ 2)) * P0 q (q + v) v (1 / 2) e (2 * √v * log (q ^ 2))
      ^ (c * kP (q + v) v (1 / 2) (2 * √v * log (q ^ 2))) / e ^ 2
      ≤ ((q : ℝ) ^ 2) ^ (((143 * c + 3 : ℕ) : ℝ) * √v) / e ^ 3 := by
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have vq : 2 * (v : ℝ) ≤ q := by exact_mod_cast hq
  have zq : 1 + ((q : ℝ) + v) ≤ q ^ 2 := by nlinarith
  have n1 : 1 ≤ √(v : ℝ) := one_le_sqrt.2 v1
  have nn : √(v : ℝ) * √v = v := mul_self_sqrt (by linarith)
  have L0 : 0 ≤ log (1 / e) := log_nonneg (by rw [one_le_div e0]; linarith)
  have eL : exp (log (1 / e)) = 1 / e := exp_log (by positivity)
  unfold P0
  generalize log (1 / e) = L at *
  generalize (q : ℝ) ^ 2 = z at *
  generalize √(v : ℝ) = n at *
  have z2 : 2 ≤ z := by linarith
  have lz : 1 / 2 ≤ log z := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos z2)
  have lz' : log z ≤ z := by linarith [log_le_sub_one_of_pos (show 0 < z by linarith)]
  have lz0 : 0 < log z := by linarith
  have hk := pc_k (q := q + v) (η := 1 / 2) (Λ := 2 * n * log z) (l := log z) hv (by norm_num)
    (by positivity) (log_le_log (by positivity) (by push_cast; linarith))
  rw [show v * log z / (2 * n * log z) = n / 2 by rw [← nn]; field_simp] at hk
  generalize kP (q + v) v (1 / 2) (2 * n * log z) = k at *
  have k13 : (k : ℝ) ≤ 13 * n := by linarith
  have ck := mul_le_mul_of_nonneg_left k13 (show (0 : ℝ) ≤ c by positivity)
  have lQ : log (1 + q) ≤ log z := log_le_log (by positivity) (by linarith)
  have lQ0 : 0 ≤ log (1 + (q : ℝ)) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have nl : log z ≤ n * log z := le_mul_of_one_le_left lz0.le n1
  have z0 : 0 < z := by linarith
  have m1 : ((c * k : ℕ) : ℝ) + 1 ≤ z := by push_cast; linarith
  have m2 : ((c * k : ℕ) : ℝ) ≤ 13 * c * n := by push_cast; linarith
  generalize c * k = m at *
  have hL : 1 + L ≤ z * exp (L / (m + 1)) := by
    have a := add_one_le_exp (L / (m + 1))
    have b : ((m : ℝ) + 1) * (L / (m + 1) + 1) = L + (m + 1) := by field_simp
    have d := mul_le_mul m1 a (by positivity) z0.le
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  have hP : ((q + v : ℕ) : ℝ) * k * (2 * n * log z + log (1 + q) + L) / (1 / 2)
      ≤ z ^ 11 * exp (L / (m + 1)) := by
    have z7 : (2 : ℝ) ^ 7 ≤ z ^ 7 := by gcongr
    calc _ ≤ z * (13 * n) * (3 * (n * log z) * (1 + L)) / (1 / 2) := by
          gcongr ?_ * ?_ * ?_ / _
          · push_cast; linarith
          · nlinarith
      _ = 78 * z * (n * n) * log z * (1 + L) := by ring
      _ ≤ z ^ 7 * z * z * z * (z * exp (L / (m + 1))) := by gcongr ?_ * _ * ?_ * ?_ * ?_ <;> linarith
      _ = _ := by ring
  have hE : exp (L / (m + 1)) ^ m ≤ 1 / e := by
    rw [← exp_nat_mul, ← eL, mul_div_assoc']
    exact exp_le_exp.2 (by rw [div_le_iff₀ (by positivity)]; linarith)
  refine ⟨by linarith, ?_⟩
  calc _ ≤ z * exp (2 * n * log z) * (z ^ 11 * exp (L / (m + 1))) ^ m / e ^ 2 := by
        gcongr ?_ * _ * ?_ ^ _ / _; linarith
    _ ≤ z * exp (2 * n * log z) * ((z ^ 11) ^ m * (1 / e)) / e ^ 2 := by rw [mul_pow]; gcongr
    _ = z ^ (1 + 2 * n + ((11 * m : ℕ) : ℝ)) / e ^ 3 := by
        rw [rpow_add z0, rpow_add z0, rpow_one, rpow_natCast, pow_mul z, rpow_def_of_pos z0, mul_comm (log z)]
        field_simp
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le (by linarith) ?_) (by positivity)
        push_cast; linarith

lemma wc_2 {a q v j : ℕ} (ha : 1 ≤ a) (hq : 2 * v ≤ q) (hj : j ≤ v) (hv : 1 ≤ v) (h2 : j ^ 2 ≤ 4 * a ^ 2 * v) :
    q ^ j ≤ ((64 * a ^ 4) ^ (64 * a ^ 4) * q.choose j) ^ 4 := by
  have B1 : 1 ≤ 64 * a ^ 4 := by have := Nat.one_le_pow 4 a ha; omega
  have C1 : 1 ≤ q.choose j := Nat.choose_pos (by omega)
  have BB := Nat.one_le_pow (64 * a ^ 4) _ B1
  by_cases h : q ≤ 64 * a ^ 4
  · exact ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right B1 (by omega))).trans
      ((Nat.le_mul_of_pos_right _ C1).trans (Nat.le_self_pow (by norm_num) _))
  have h4 : (2 * j) ^ 4 ≤ q ^ 3 :=
    calc _ = 16 * (j ^ 2) ^ 2 := by ring
      _ ≤ 16 * (4 * a ^ 2 * v) ^ 2 := by gcongr
      _ = 64 * a ^ 4 * (2 * v) ^ 2 := by ring
      _ ≤ q * q ^ 2 := by gcongr; omega
      _ = _ := by ring
  have h5 : q ^ j ≤ q.choose j * (2 * j) ^ j :=
    calc _ ≤ (2 * (q + 1 - j)) ^ j := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2 ^ j * (j.factorial * q.choose j) := by
          rw [mul_pow, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ ≤ 2 ^ j * (j ^ j * q.choose j) := by gcongr; exact Nat.factorial_le_pow j
      _ = _ := by rw [mul_pow]; ring
  have h6 : q ^ j * (q ^ 3) ^ j ≤ q.choose j ^ 4 * (q ^ 3) ^ j :=
    calc _ = (q ^ j) ^ 4 := by ring
      _ ≤ (q.choose j * (2 * j) ^ j) ^ 4 := Nat.pow_le_pow_left h5 _
      _ = q.choose j ^ 4 * ((2 * j) ^ 4) ^ j := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 4]
      _ ≤ _ := by gcongr
  exact (Nat.le_of_mul_le_mul_right h6 (Nat.pow_pos (Nat.pow_pos (by omega)))).trans
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ BB) _)

theorem binomial_floor : BinomialFloor := by
  obtain ⟨c, H⟩ := forger_bound_small_msg
  obtain ⟨a, ha⟩ : ∃ a, a = 8 * (143 * c + 3) := ⟨_, rfl⟩
  refine ⟨a, 8 * (64 * a ^ 4) ^ (64 * a ^ 4), ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc v q δ μ hb hv hq hj hα δ0 δ1 μ0 μ1 hM
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have n1 : 1 ≤ √(v : ℝ) := one_le_sqrt.2 v1
  have nn : √(v : ℝ) ^ 2 = v := sq_sqrt (by linarith)
  have a1 : 1 ≤ a := by omega
  have a1' : (1 : ℝ) ≤ a := by exact_mod_cast a1
  have j1 : a * √v ≤ (⌈a * √v⌉₊ : ℕ) := Nat.le_ceil _
  have j2 : ((⌈a * √v⌉₊ : ℕ) : ℝ) ≤ 2 * a * √v := by
    have := Nat.ceil_lt_add_one (show 0 ≤ a * √v by positivity)
    have := one_le_mul_of_one_le_of_one_le a1' n1
    linarith
  generalize ⌈a * √v⌉₊ = j at *
  have b := wc_2 a1 hq hj hv (by
    have : (j : ℝ) ^ 2 ≤ 4 * a ^ 2 * v :=
      (pow_le_pow_left₀ (by positivity) j2 2).trans_eq (by rw [mul_pow, nn]; ring)
    exact_mod_cast this)
  generalize (64 * a ^ 4) ^ (64 * a ^ 4) = B at *
  have e0 : 0 < min (1 / 2) ((δ + μ) / 2) := lt_min (by norm_num) (by positivity)
  have e3 : μ * δ ^ 2 ≤ 8 * min (1 / 2) ((δ + μ) / 2) ^ 3 := by
    rcases min_choice (1 / 2 : ℝ) ((δ + μ) / 2) with h | h <;> rw [h]
    · have := mul_le_one₀ μ1 (sq_nonneg δ) (pow_le_one₀ δ0.le δ1); linarith
    · nlinarith [pow_pos δ0 3, pow_pos μ0 3, mul_pos μ0 (pow_pos δ0 2), mul_pos δ0 (pow_pos μ0 2)]
  have e1 := min_le_left (1 / 2 : ℝ) ((δ + μ) / 2)
  have e2 := min_le_right (1 / 2 : ℝ) ((δ + μ) / 2)
  generalize min (1 / 2) ((δ + μ) / 2) = e at *
  have ha' : (a : ℝ) = 8 * (143 * c + 3 : ℕ) := by exact_mod_cast ha
  obtain ⟨w1, w2⟩ := wc_1 c hv hq e0 e1 (by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (j1.trans (Nat.cast_le.2 hj))
    exact_mod_cast (show 13 * c + 1 ≤ a by omega))
  have w3 : ((q : ℝ) ^ 2) ^ (((143 * c + 3 : ℕ) : ℝ) * √v) ≤ B * q.choose j := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      (le_trans (b := (q : ℝ) ^ j) ?_ (by exact_mod_cast b))
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity), ← rpow_mul (by positivity), ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le q1 (le_trans (le_of_eq ?_) j1)
    rw [ha']; push_cast; ring
  have w4 := w2.trans (show _ ≤ ((8 * B : ℕ) : ℝ) * q ^ 2 * q.choose j / (μ * δ ^ 2) by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul w3 e3 (by positivity) (by positivity)).trans ?_
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ B * q.choose j * (8 * e ^ 3) by positivity)
      (one_le_pow₀ (n := 2) q1)
    push_cast; linarith)
  obtain ⟨T, A, h1, h2, h3⟩ := H X Y M R0 R SK PK S sc q q v (q + v) (1 / 2) e _ hb hv le_rfl
    (by norm_num) le_rfl e0 e1 w1 (w4.trans hM)
  have := sc.pc_good (1 / 2)
  exact ⟨T, A, h1.trans w4, h2, by linarith⟩
end PlainSigFloors
#print axioms PlainSigFloors.forger_bound_small_msg
#print axioms PlainSigFloors.binomial_floor
