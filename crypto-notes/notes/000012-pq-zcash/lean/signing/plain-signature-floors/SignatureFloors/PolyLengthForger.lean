-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LastStageCore
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma lf_setup {Q0 q k J : ℕ} {η δ γ : ℝ} (hq : 2 ≤ q) (η0 : 0 < η) (η1 : η ≤ 1 / 2) (δ0 : 0 < δ)
    (δ1 : δ ≤ 1 / 2) (hk : 2 ≤ k) (hJ : 1 ≤ J) (hγ : 1 ≤ γ) :
    ∃ r g R' : ℕ, RL q J η = 1 + R' ∧ 16 ≤ PL Q0 q k J γ η δ ∧ (r : ℝ) ≤ PL Q0 q k J γ η δ ^ 3 ∧
      8 * q * k * J ≤ r ∧ 1 + R' ≤ r ∧ 0 < R' ∧ (J : ℝ) * (q / R') ≤ η / 64 ∧ (2 : ℝ) ^ γ ≤ g ∧
      (g : ℝ) ≤ 2 * 2 ^ γ ∧ g ≤ r ^ r ∧ 1 + Q0 ≤ r ^ r ∧ 128 * J ≤ η * δ * r := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have l0 : 0 ≤ Real.log (1 + Q0) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have e0 : 0 < η * δ := by positivity
  have e1 : η * δ ≤ 1 / 4 := by nlinarith
  have eP : η * δ * PL Q0 q k J γ η δ = q * k * J * (γ + Real.log (1 + Q0)) := by
    rw [PL, mul_div_cancel₀ _ e0.ne']
  have P0 : 0 ≤ PL Q0 q k J γ η δ := by unfold PL; positivity
  generalize PL Q0 q k J γ η δ = P at *
  have a1 : 2 * (q * J : ℝ) ≤ q * k * J := by nlinarith [mul_pos (show (0 : ℝ) < q by linarith) (show (0 : ℝ) < J by linarith)]
  have a2 : 2 * (J : ℝ) ≤ q * J := by nlinarith
  have a3 : (q * k * J : ℝ) ≤ η * δ * P := by rw [eP]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have a4 : η * δ * P ≤ P / 4 := by nlinarith
  have a5 : γ + Real.log (1 + Q0) ≤ P := by
    have : γ + Real.log (1 + Q0) ≤ η * δ * P := by
      rw [eP]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  have P16 : 16 ≤ P := by linarith
  have c1 := Nat.le_ceil P
  have c2 := Nat.ceil_lt_add_one P0
  generalize ⌈P⌉₊ = n at c1 c2
  have n16 : 16 ≤ n := by exact_mod_cast P16.trans c1
  have x0 : 0 < 64 * (q : ℝ) * J / η := by positivity
  have d1 := Nat.le_ceil (64 * (q : ℝ) * J / η)
  have d2 := Nat.ceil_lt_add_one x0.le
  have d3 : 64 * (q : ℝ) * J / η ≤ 16 * P := by
    rw [div_le_iff₀ η0]; nlinarith [mul_le_mul_of_nonneg_left δ1 (mul_nonneg η0.le P0)]
  have g1 : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) (by linarith)
  have g2 := Nat.ceil_lt_add_one (zero_le_one.trans g1)
  refine ⟨32 * n, ⌈(2 : ℝ) ^ γ⌉₊, ⌈64 * (q : ℝ) * J / η⌉₊, rfl, P16, ?_, ?_, ?_, Nat.ceil_pos.2 x0, ?_,
    Nat.le_ceil _, by linarith, ?_, ?_, ?_⟩
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left (show 256 ≤ P ^ 2 by nlinarith) P0]
  · rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith
  · rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith
  · rw [div_le_iff₀ η0] at d1
    rw [← mul_div_assoc, div_le_div_iff₀ (x0.trans_le (Nat.le_ceil _)) (by norm_num)]; linarith
  · refine le_trans (Nat.ceil_le.2 ?_) (Nat.pow_le_pow_left (show 2 ≤ 32 * n by omega) _)
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
    calc _ = Real.exp (Real.log (1 + Q0)) := by rw [Real.exp_log (by positivity)]; push_cast; rfl
      _ ≤ Real.exp ((32 * n : ℕ) * 1) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ = Real.exp 1 ^ (32 * n) := Real.exp_nat_mul _ _
      _ ≤ _ := by gcongr; push_cast; linarith [Real.exp_one_lt_d9]
  · push_cast; nlinarith [mul_le_mul_of_nonneg_left c1 e0.le]

lemma lf_B {n l v k J g p : ℕ} {η γ : ℝ} (hn : n ≤ 2 ^ (l + 1)) (η0 : 0 < η) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    (hl : l + 1 + Real.logb 2 (32 / η) ≤ J * k * γ) (hg : (2 : ℝ) ^ γ ≤ g) (hv : v + 1 ≤ p) :
    n * (((v : ℝ) + 1) ^ k * (1 / ((g : ℝ) * p ^ 2) ^ k)) ^ J ≤ η / 32 * (1 / p) := by
  have vp : (v : ℝ) + 1 ≤ p := by exact_mod_cast hv
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have G0 : (0 : ℝ) < 2 ^ γ := by positivity
  have a : (n : ℝ) * (32 / η) ≤ (2 ^ γ) ^ (k * J) := by
    calc _ ≤ (2 : ℝ) ^ (l + 1) * (32 / η) := by gcongr; exact_mod_cast hn
      _ = 2 ^ ((l : ℝ) + 1 + Real.logb 2 (32 / η)) := by
          rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by positivity),
            ← Real.rpow_natCast]; push_cast; rfl
      _ ≤ 2 ^ (γ * (k * J : ℕ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = _ := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  generalize (2 : ℝ) ^ γ = G at *
  calc _ ≤ n * ((p : ℝ) ^ k * (1 / (G * p ^ 2) ^ k)) ^ J := by gcongr
    _ = n / G ^ (k * J) * (1 / p ^ (k * J)) := by
        rw [mul_one_div, ← div_pow, ← pow_mul, show (p : ℝ) / (G * p ^ 2) = 1 / (G * p) by field_simp,
          div_pow, mul_pow]
        field_simp; simp
    _ ≤ _ := by
        refine mul_le_mul ?_ (one_div_le_one_div_of_le (by positivity) (le_self_pow₀ p1 (by positivity)))
          (by positivity) (by positivity)
        rw [← mul_div_assoc, div_le_iff₀ η0] at a
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

section
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable (sc : Scheme X Y M R0 R SK PK S)

lemma Scheme.lf_world {Q0 qS v q J t0 R' : ℕ} (k0 : ℕ) (e : ℝ) {η : ℝ} (hb : sc.Bounds Q0 qS v)
    (hq : qS + 1 ≤ q) (hQ : Q0 ≤ t0) (hR : 0 < R') (hη : (J : ℝ) * (q / R') ≤ η / 64) (r : R0) (f : X → Y)
    (h : η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)) : 63 / 64 * η ≤ sc.lsA t0 R' k0 e J r f
      + ∑ j ∈ range J, sc.lsG (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k0 e r f := by
  have a := sc.ls_world t0 R' k0 e hb hQ hR r f J
  have b : (J : ℝ) * ((qS + 1) / R') ≤ J * (q / R') := by gcongr; exact_mod_cast hq
  linarith

lemma Scheme.lf_mix (pb er : R0 → (X → Y) → ℝ) {η D a : ℝ} (n : ℕ) (a0 : 0 < a) (a1 : a ≤ 1)
    (h1 : ∀ r f, 0 ≤ pb r f ∧ pb r f ≤ 1) (h2 : ∀ r f, 0 ≤ er r f) (h3 : sc.EW er ≤ D)
    (h4 : ∀ r f, (η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)) → 2 * a - er r f ≤ pb r f) :
    sc.prGoodWorld η - 1 / a * D - 1 / a * (1 / (n + 1)) ≤ sc.EW fun r f => 1 - (1 - pb r f) ^ n := by
  have ia : 0 < 1 / a := by positivity
  refine le_trans (b := sc.EW fun r f => ind (η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f))
    - 1 / a * er r f - 1 / a * (1 / (n + 1))) ?_ (Law.E_mono _ fun r => Law.E_mono _ fun f => ?_)
  · have := mul_le_mul_of_nonneg_left h3 ia.le
    simp only [Scheme.EW, Scheme.prGoodWorld, Law.E_sub, Law.E_mul, Law.E_const] at this ⊢
    linarith
  · obtain ⟨p0, p1⟩ := h1 r f
    have e0 := mul_nonneg ia.le (h2 r f)
    have q1 := pow_le_one₀ (n := n) (sub_nonneg.2 p1) (by linarith)
    have n0 : (0 : ℝ) ≤ 1 / a * (1 / (n + 1)) := by positivity
    beta_reduce
    by_cases g : η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)
    · rw [ind_pos g]
      by_cases u : er r f ≤ a
      · have c := pow_le_pow_left₀ (sub_nonneg.2 p1) (b := 1 - a) (by linarith [h4 r f g]) n
        have d := mul_le_mul_of_nonneg_left (a_pow_le a0.le a1 n) ia.le
        rw [← mul_assoc, one_div_mul_cancel a0.ne', one_mul] at d
        linarith
      · have d := mul_le_mul_of_nonneg_left (not_le.1 u).le ia.le
        rw [one_div_mul_cancel a0.ne'] at d
        linarith
    · rw [ind_neg g]; linarith
end

set_option maxHeartbeats 800000 in
theorem length_floor_of (H : ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (pa : Par) (tok : Finset ℕ), sc.Hyp pa → ¬ pa.ad →
    sc.HitSumLe pa tok ∧ sc.LNext pa tok ∧ sc.LTokens pa tok ∧ sc.LCodeScaled pa tok ∧ sc.LCode pa tok ∧ sc.LR pa tok) :
    LengthFloorSingle := by
  refine ⟨7000, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc Q0 qS v q k J l η δ γ hb hd hS hv hq η0 η1 δ0 δ1 hk hJ hγ hl hM hδ
  obtain ⟨p, g, R', e, P16, pP, f1, f2, f3, f4, g1, g2, g3, f5, f6⟩ :=
    lf_setup (Q0 := Q0) (show 2 ≤ q by omega) η0 η1 δ0 δ1 hk hJ hγ
  rw [e] at hM ⊢
  generalize PL Q0 q k J γ η δ = P at *
  have qk : 8 * q * k ≤ p := (Nat.le_mul_of_pos_right _ hJ).trans f1
  have q16 : 8 * q * 2 ≤ 8 * q * k := Nat.mul_le_mul_left _ hk
  have Jp : J ≤ p := (Nat.le_mul_of_pos_left _ (by omega)).trans f1
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have ed : η * δ ≤ 1 / 4 := by nlinarith
  have p512 : (512 : ℝ) ≤ p := by nlinarith [mul_le_mul_of_nonneg_right ed (Nat.cast_nonneg (α := ℝ) p)]
  have hp : 512 ≤ p := by exact_mod_cast p512
  have pw : ∀ a b : ℕ, 3 * a ≤ b → (p : ℝ) ^ a ≤ P ^ b := fun a b hab =>
    calc (p : ℝ) ^ a ≤ (P ^ 3) ^ a := by gcongr
      _ = P ^ (3 * a) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hab
  have G1 : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) (by linarith)
  have hg : 1 ≤ g := by exact_mod_cast G1.trans g1
  have t0a : p ^ 52 ≤ (1 + Q0) * p ^ 52 := Nat.le_mul_of_pos_left _ (by omega)
  have t0b : 1 + Q0 ≤ (1 + Q0) * p ^ 52 := Nat.le_mul_of_pos_right _ (by positivity)
  set t0 := (1 + Q0) * p ^ 52 with ht0
  set el := 1 / ((g : ℝ) * p ^ 2) ^ k with hel
  have hA := (sc.lsA_mean t0 R' k el hb hd (by positivity) J).trans
    (lf_B hS η0 (by omega) hJ hl g1 (show v + 1 ≤ p by omega))
  have G0 : ∀ t u r f, 0 ≤ sc.lsG t u k el r f := fun t u r f => by
    rw [← sc.rho.iid_const 0 t []]
    exact Law.iid_mono _ _ _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
  have hsum : 63 / 64 * η * sc.prGoodWorld η ≤ sc.EW (sc.lsA t0 R' k el J) +
      ∑ j ∈ range J, sc.EW (sc.lsG (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k el) := by
    simp only [Scheme.prGoodWorld, Scheme.EW, ← Law.E_mul, ← Law.E_sum, ← Law.E_add]
    refine Law.E_mono _ fun r => Law.E_mono _ fun f => ?_
    by_cases h : η ≤ sc.rho.E fun ρ => ind (sc.Acc r f ρ f)
    · rw [ind_pos h, mul_one]; exact sc.lf_world k el hb (by omega) (by omega) f3 f4 r f h
    · rw [ind_neg h, mul_zero]
      exact add_nonneg (sc.lsA_nonneg ..) (sum_nonneg fun _ _ => G0 ..)
  obtain ⟨j, hj, hγj⟩ := exists_le_of_sum_le (s := range J) (f := fun _ => 1 / (p : ℝ))
    (g := fun j => sc.EW (sc.lsG (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k el))
    ⟨0, mem_range.2 hJ⟩ (by
      rw [sum_const, card_range, nsmul_eq_mul]
      have a : 128 * (J * (1 / (p : ℝ))) ≤ η * δ := by
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ (by linarith)]; exact f6
      have ip : 0 < 1 / (p : ℝ) := by positivity
      have b := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 63 / 64 * η by positivity)
      have c := mul_le_mul_of_nonneg_right (show η / 32 ≤ J by linarith) ip.le
      have d := mul_pos (show (0 : ℝ) < J by linarith) ip
      linarith)
  have tt : t0 ≤ t0 * (1 + R') ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  have tB : t0 * (1 + R') ^ j ≤ (1 + Q0) * (1 + R') ^ J * p ^ 52 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (mem_range.1 hj).le)).trans_eq (by
      rw [ht0]; ring)
  generalize t0 * (1 + R') ^ j = t at hγj tt tB
  have t2 : t ≤ p ^ (3 * p) := tB.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul f5
    (Nat.pow_le_pow_left f2 J))).trans (by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)))
  have hn := num_parL (Q0 := Q0) (qS := qS) (v := v) (q := q) (k0 := k) (t := t) (u := t * R') (g := g)
    (p := p) (by omega) (by omega) (by omega) (by omega) (by linarith) (by omega) (by omega) t2 hg g3
    (by nlinarith [Nat.mul_le_mul_right t f2]) (ad := False) le_rfl (by simp)
  have hh := sc.fin_hyp hn hb hq False.elim
  have had : ¬ (parL Q0 qS v q k t (t * R') g p False 0).ad := id
  have hgam : 1 / (p : ℝ) ≤ sc.gam (parL Q0 qS v q k t (t * R') g p False 0) := by
    refine hγj.trans_eq ?_
    rw [Scheme.gam, Scheme.Ef, Scheme.PO_E]
    simp only [sc.ls_bridge _ had]; rfl
  have e1 : (parL Q0 qS v q k t (t * R') g p False 0).t = t := rfl
  have e2 : (parL Q0 qS v q k t (t * R') g p False 0).k = 2 * k := rfl
  generalize parL Q0 qS v q k t (t * R') g p False 0 = pa at hn hgam hh e1 e2 had
  set B : ℝ := (1 + Q0) * ((1 + R' : ℕ) : ℝ) ^ J with hB
  have B0 : 0 ≤ B := by positivity
  have IB : ((pa.t + pa.nw : ℕ) : ℝ) ≤ B * p ^ 53 := by
    have := hn.nwt
    have tB' : (pa.t : ℝ) ≤ B * p ^ 52 := by rw [e1, hB]; exact_mod_cast tB
    have z : 0 ≤ B * p ^ 52 := by positivity
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ p by linarith) z
    rw [Nat.cast_add, pow_succ (n := 52), ← mul_assoc]; linarith
  obtain ⟨T, A, hT, hA, hw⟩ := sc.fin_core hn hgam (fun tok => H X Y M R0 R SK PK S sc pa tok hh had)
    (le_trans (by
      calc _ ≤ B * (p : ℝ) ^ 53 * p ^ (1000 * pa.k + 4) := by gcongr
        _ = B * p ^ (1000 * pa.k + 57) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) B0) hM)
  refine ⟨_, T, A, IB.trans (mul_le_mul_of_nonneg_left (pw _ _ (by omega)) B0),
    hT.trans ?_, hA, le_trans (one_div_le_one_div_of_le (by positivity) (pw _ _ (by omega))) hw⟩
  have tI : (t : ℝ) ≤ (pa.t + pa.nw : ℕ) := Nat.cast_le.2 (by omega)
  generalize pa.t + pa.nw = N at tI
  rw [e2]; push_cast
  calc _ ≤ (N : ℝ) * (p * 2 ^ γ * N * p ^ (120 * k + 59) * p ^ (1000 * (2 * k) + 7)) := by
        gcongr _ * (?_ * ?_ * _ * _)
        exact g2.trans (by gcongr; linarith)
    _ = N ^ 2 * 2 ^ γ * p ^ (2120 * k + 67) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by positivity)
end PlainSigFloors
#print axioms PlainSigFloors.length_floor_of
