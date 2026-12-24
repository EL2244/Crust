-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.JointBoundForgers
open scoped Classical
noncomputable section
namespace PlainSigFloors
open Real

lemma CScheme.pc_good {X Y M R0 R C SK PK S : Type} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] [Fintype C] (sc : CScheme X Y M R0 R C SK PK S) (η : ℝ) :
    sc.alpha - η ≤ (1 - η) * sc.prGoodWorld η ∧ sc.alpha ≤ 1 ∧ 0 ≤ sc.prGoodWorld η := by
  refine ⟨?_, Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _,
    Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _⟩
  rw [← sc.lift_alpha, ← sc.lift_good]; exact sc.lift.pc_good η

theorem forger_level_calls : ForgerCostLevelCalls := by
  obtain ⟨c0, H⟩ := forger_bound_single_all
  refine ⟨5096 * c0 + 16, by omega, ?_⟩
  intro X Y M R0 R C SK PK S _ _ _ _ _ _ _ sc Q0 v q qs lam hb hv hq h2 hqs hα l1 l2 hM hL
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast h2
  have b0 : 0 < logb 2 q := logb_pos (by norm_num) (by linarith)
  have lam0 : 0 ≤ lam := le_trans (by positivity) l2
  have G0 : 0 < min (qs : ℝ) (2 ^ (lam / 2)) := lt_min (by exact_mod_cast hqs) (by positivity)
  have G1 := min_le_left (qs : ℝ) (2 ^ (lam / 2))
  have G2 := min_le_right (qs : ℝ) (2 ^ (lam / 2))
  generalize min (qs : ℝ) (2 ^ (lam / 2)) = G at *
  have d0 : 0 < (1 + Q0) * (q : ℝ) ^ (5096 * c0 + 16) := by positivity
  have hG := (eq_div_iff d0.ne').1 (rpow_logb two_pos (by norm_num) (div_pos G0 d0))
  generalize logb 2 (G / ((1 + Q0) * (q : ℝ) ^ (5096 * c0 + 16))) = x at *
  by_contra hc
  rw [not_le, lt_div_iff₀ (by positivity), mul_assoc, one_div_mul_eq_div,
    lt_div_iff₀' (by positivity)] at hc
  have x0 : 0 < x := by
    by_contra hx
    exact absurd (lt_of_le_of_lt (by positivity) hc)
      (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos lam0 (not_lt.1 hx)))
  obtain ⟨a1, a2, a3, a4⟩ := pc_2 c0 hv (show v ≤ q by omega) h2 x0 l1 l2 hG G2 hc.le
  have Λ1 : 1 ≤ x * log 2 + 1 := by have := log_pos (x := 2) (by norm_num); nlinarith
  have P0 : 0 < PP Q0 q v (1 / 4) (1 / 4) (x * log 2 + 1) := by
    linarith [(fin_P (Q0 := Q0) (η := 1 / 4) (δ := 1 / 4) hv (show v ≤ q by omega) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) Λ1).2.2.2]
  have u4 : (4 : ℝ) ≤ 2 ^ (lam / 8) := by
    have := rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (2 : ℝ) ≤ lam / 8 by linarith)
    norm_num at this; exact this
  have e4 : (2 : ℝ) ^ (lam / 2) = (2 ^ (lam / 8)) ^ 4 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have e8 : (2 : ℝ) ^ lam = (2 ^ (lam / 8)) ^ 8 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; congr 1; push_cast; ring
  rw [e4] at G2
  rw [e8] at hM hL
  generalize (2 : ℝ) ^ (lam / 8) = u at *
  have u0 : 0 < u := by linarith
  have W0 := pow_pos P0 (c0 * kP q v (1 / 4) (x * log 2 + 1))
  obtain ⟨N, T, A, h1, h3, h4, h5⟩ := H X Y M R0 R C SK PK S sc Q0 v q (1 / 4) (1 / 4) _ hb hv hq
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Λ1
    ((mul_le_mul (a2.trans G2) a4 W0.le (by positivity)).trans (le_trans (by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by norm_num)) hM))
    (by linarith [(sc.pc_good (1 / 4)).1])
  have lv := hL A N (T + 1) (Nat.cast_le.1 ((h1.trans a1).trans G1)) (by omega) fun k => ⟨(h4 k).1, (h4 k).2.mono (by omega)⟩
  have hN : (N : ℝ) ≤ u ^ 4 * u := ((h1.trans a1).trans G2).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hT := h3.trans (mul_le_mul ((h1.trans a1).trans G2) a4 W0.le (by positivity))
  have z := ((one_div_le_one_div_of_le W0 a4).trans h5).trans lv
  rw [div_le_div_iff₀ u0 (by positivity)] at z
  push_cast at z
  have u5 : 1 ≤ u ^ 4 * u := by rw [← pow_succ]; exact one_le_pow₀ (by linarith)
  have y1 := mul_le_mul_of_nonneg_right (show (N : ℝ) + ((T : ℝ) + 1) ≤ 3 * (u ^ 4 * u) by linarith) u0.le
  have y2 := mul_lt_mul_of_pos_left (show 3 < u ^ 2 by nlinarith) (pow_pos u0 6)
  linarith

lemma k_le {q v : ℕ} {η Λ : ℝ} (η0 : 0 < η) (Λ0 : 0 < Λ) :
    (kP q v η Λ : ℝ) ≤ 4 / η * (v * log (1 + q / v) / Λ + 1) + 1 := by
  have l0 : 0 ≤ log (1 + q / v) := log_nonneg (le_add_of_nonneg_right (by positivity))
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma va_le {q v : ℕ} (hv : 1 ≤ v) : v * log (1 + q / v) ≤ q := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  have := log_le_sub_one_of_pos (show 0 < 1 + (q : ℝ) / v by positivity)
  calc _ ≤ v * ((q : ℝ) / v) := by gcongr; linarith
    _ = _ := by field_simp

lemma tot (c0 : ℕ) {q : ℕ} {b s τ : ℝ} (hq : 1 ≤ q) (b1 : 1 ≤ b)
    (hs : (3456 * c0 * b) ^ 2 + 24 + b ≤ s) (t1 : (24 * c0 + 6 : ℕ) * log s ≤ τ) (t2 : τ ≤ s / 2)
    (hc : (3072 * c0 * b + 1) * q < τ * s / log s) :
    1 ≤ τ / 2 ∧ (1 + q) * exp (τ / 2) ≤ exp τ ∧
    (1 + q) * exp (τ / 2) * PP q q q (1 / b / 2) (1 / b / 2) (τ / 2) ^ c0 ≤ exp τ ∧
    PP q q q (1 / b / 2) (1 / b / 2) (τ / 2) ^ (c0 * kP q q (1 / b / 2) (τ / 2)) ≤ exp (s / 8) := by
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have c0' : (0 : ℝ) ≤ c0 := by positivity
  have sq0 := sq_nonneg (3456 * c0 * b)
  have s24 : 24 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  have l1 : 1 ≤ log s := by
    rw [le_log_iff_exp_le s0]; linarith [exp_one_lt_d9]
  push_cast at t1
  have cl : 0 ≤ c0 * log s := by positivity
  have τ6 : 6 ≤ τ := by linarith
  have cb : 0 ≤ c0 * b := by positivity
  rw [lt_div_iff₀ (by linarith)] at hc
  have qs : (q : ℝ) ≤ s ^ 2 := by
    have : (q : ℝ) ≤ (3072 * c0 * b + 1) * q * log s := by
      calc (q : ℝ) = 1 * q * 1 := by ring
        _ ≤ _ := by gcongr; linarith
    nlinarith
  have hk := k_le (q := q) (v := q) (η := 1 / b / 2) (Λ := τ / 2) (by positivity) (by linarith)
  have hk2 : (kP q q (1 / b / 2) (τ / 2) : ℝ) ≤ 16 * b * (q / τ) + 9 * b := by
    have := va_le (q := q) hq
    calc _ ≤ 4 / (1 / b / 2) * (q / (τ / 2) + 1) + b := hk.trans (by gcongr)
      _ = _ := by field_simp; ring
  have eP : PP q q q (1 / b / 2) (1 / b / 2) (τ / 2)
      = q * kP q q (1 / b / 2) (τ / 2) * (τ / 2 + log (1 + q)) * (4 * b ^ 2) := by
    unfold PP; field_simp; ring
  rw [eP]
  generalize kP q q (1 / b / 2) (τ / 2) = k at *
  have bs : b ≤ s := by linarith
  have k4 : (k : ℝ) ≤ s ^ 4 := by
    have a : (q : ℝ) / τ ≤ s ^ 2 := (div_le_self (by linarith) (by linarith)).trans qs
    have a2 : 16 * b * (q / τ) ≤ 16 * s * s ^ 2 := by gcongr
    have a3 : 9 * s ≤ s ^ 3 := by nlinarith
    have a4 : 17 * s ^ 3 ≤ s * s ^ 3 := by gcongr; linarith
    nlinarith
  have lq0 : 0 ≤ log (1 + (q : ℝ)) := log_nonneg (by linarith)
  have q3 : 1 + (q : ℝ) ≤ s ^ 3 := by nlinarith
  have lq : τ / 2 + log (1 + q) ≤ s ^ 3 := by
    have := log_le_sub_one_of_pos (show 0 < 1 + (q : ℝ) by positivity)
    nlinarith
  have hP : q * k * (τ / 2 + log (1 + q)) * (4 * b ^ 2) ≤ s ^ 12 := by
    calc _ ≤ s ^ 2 * s ^ 4 * s ^ 3 * (s * s ^ 2) := by gcongr; linarith
      _ = _ := by ring
  have top : (1 + q) * exp (τ / 2) * (s ^ 12) ^ c0 ≤ exp τ := by
    calc _ ≤ s ^ 3 * exp (τ / 2) * (s ^ 12) ^ c0 := by gcongr
      _ = exp (τ / 2 + (12 * c0 + 3 : ℕ) * log s) := by
          rw [exp_add, exp_nat_mul, exp_log s0]; ring
      _ ≤ _ := exp_le_exp.2 (by push_cast; linarith)
  refine ⟨by linarith, le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (one_le_pow₀ (by linarith)))) top, le_trans (by gcongr) top, ?_⟩
  calc _ ≤ (s ^ 12) ^ (c0 * k) := by gcongr
    _ = exp ((12 * (c0 * k) : ℕ) * log s) := by rw [exp_nat_mul, exp_log s0, pow_mul s]
    _ ≤ _ := by
        refine exp_le_exp.2 ?_
        have a := mul_le_mul_of_nonneg_left hk2 cl
        have a1 : 3072 * c0 * b * (q / τ) * log s ≤ s := by
          rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          have : (0 : ℝ) ≤ q * log s := by positivity
          nlinarith
        have r0 := sqrt_nonneg s
        have rr := mul_self_sqrt s0.le
        have r1 : 3456 * c0 * b ≤ √s := le_sqrt_of_sq_le (by linarith)
        have r2 : log s ≤ 2 * √s := by
          have := log_le_sub_one_of_pos (sqrt_pos.2 s0)
          rw [log_sqrt s0.le] at this; linarith
        have r3 := mul_le_mul r1 r2 (by linarith) r0
        push_cast; linarith

theorem totalCallFloor : TotalCallFloor := by
  obtain ⟨c0, H⟩ := forger_bound_single_all
  refine ⟨24 * c0 + 6, fun a a0 => ⟨3072 * c0 * (1 / a) + 1,
    exp ((3456 * c0 * (1 / a)) ^ 2 + 24 + 1 / a), by positivity, ?_⟩⟩
  intro X Y M R0 R C SK PK S _ _ _ _ _ _ _ sc q T sec hb hq hα hs h1 h2 hM hL
  obtain ⟨g1, g2, g3⟩ := sc.pc_good (a / 2)
  have sec0 : 0 < sec := (exp_pos _).trans_le hs
  have hs' := (le_log_iff_exp_le sec0).2 hs
  have b1 : 1 ≤ 1 / a := by rw [one_le_div a0]; linarith
  have s24 : 24 ≤ log sec := by linarith [sq_nonneg (3456 * c0 * (1 / a))]
  have T0 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) h1
  have t1 := log_le_log (by positivity) h1
  have t2 := log_le_log (by positivity) h2
  rw [log_pow] at t1 t2
  by_contra hc
  obtain ⟨Λ1, a2, a1, a4⟩ := tot c0 hq b1 hs' t1 (by push_cast at t2; linarith) (not_le.1 hc)
  rw [exp_log T0] at a1 a2
  rw [one_div_one_div] at a1 a4
  have e8 : sec = exp (log sec / 8) ^ 8 := by
    rw [← exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ (by norm_num), exp_log sec0]
  have u4 : 4 ≤ exp (log sec / 8) := by linarith [add_one_le_exp (log sec / 8)]
  generalize exp (log sec / 8) = u at *
  have u0 : 0 < u := by linarith
  have G2 : (T : ℝ) ≤ u ^ 4 := by
    refine (pow_le_pow_iff_left₀ T0.le (by positivity) two_ne_zero).1 (h2.trans_eq ?_)
    rw [e8]; ring
  have P0 : 0 < PP q q q (a / 2) (a / 2) (log T / 2) :=
    pos_of_mul_pos_left (lt_of_lt_of_le two_pos ((fin_P (Q0 := q) (η := a / 2) (δ := a / 2) hq le_rfl
      (by linarith) (by linarith) (by linarith) (by linarith) Λ1).2.2.2.trans_eq (mul_comm _ _)))
      (by positivity)
  have W0 := pow_pos P0 (c0 * kP q q (a / 2) (log T / 2))
  obtain ⟨ρ0⟩ := CellLearner.law_nonempty ((Law.unif M).prod sc.coin)
  obtain ⟨N, t, A, h3', h3, h4, h5⟩ := H X Y M R0 R C SK PK S sc q q q (a / 2) (a / 2) _
    (fun c => ⟨fun r f => (Finset.card_le_card Finset.subset_union_left).trans (hb c r f ρ0),
      fun r f ρ => (Finset.card_le_card Finset.subset_union_right).trans (hb c r f ρ),
      fun r f ρ => (Finset.card_le_card (Finset.subset_union_right.trans
        Finset.subset_union_right)).trans (hb c r f ρ)⟩) hq le_rfl
    (by linarith) (by linarith) (by linarith) (by linarith) Λ1
    ((mul_le_mul (a2.trans G2) a4 W0.le (by positivity)).trans (le_trans (by
      rw [← pow_succ, e8]; exact pow_le_pow_right₀ (by linarith) (by norm_num)) hM))
    (by nlinarith)
  have lv := hL A N (t + 1) (Nat.cast_le.1 (h3'.trans a1)) (by omega)
    fun k => ⟨(h4 k).1, (h4 k).2.mono (by omega)⟩
  have hN : (N : ℝ) ≤ u ^ 4 * u :=
    ((h3'.trans a1).trans G2).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hT := h3.trans (mul_le_mul ((h3'.trans a1).trans G2) a4 W0.le (by positivity))
  have z := ((one_div_le_one_div_of_le W0 a4).trans h5).trans lv
  rw [e8, div_le_div_iff₀ u0 (by positivity)] at z
  push_cast at z
  have u5 : 1 ≤ u ^ 4 * u := by rw [← pow_succ]; exact one_le_pow₀ (by linarith)
  have y1 := mul_le_mul_of_nonneg_right
    (show (N : ℝ) + ((t : ℝ) + 1) ≤ 3 * (u ^ 4 * u) by linarith) u0.le
  have y2 := mul_lt_mul_of_pos_left (show 3 < u ^ 2 by nlinarith) (pow_pos u0 6)
  linarith
end PlainSigFloors
#print axioms PlainSigFloors.forger_bound_single_all
#print axioms PlainSigFloors.forger_level_calls
#print axioms PlainSigFloors.totalCallFloor
