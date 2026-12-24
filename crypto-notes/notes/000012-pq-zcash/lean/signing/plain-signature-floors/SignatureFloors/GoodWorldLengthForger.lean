-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.PolyLengthForger
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

set_option maxHeartbeats 1600000 in
theorem length_floor_repeated_of (H : ∀ (X Y M R0 R SK PK S : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]
    [Fintype R0] [Fintype R] (sc : Scheme X Y M R0 R SK PK S) (pa : Par) (tok : Finset ℕ), sc.Hyp pa → ¬ pa.ad →
    sc.HitSumLe pa tok ∧ sc.LNext pa tok ∧ sc.LTokens pa tok ∧ sc.LCodeScaledK pa tok ∧ sc.LCodeK pa tok ∧ sc.LRK pa tok) :
    LengthFloorRepeated := by
  refine ⟨40000, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc Q0 qS v q k J l η δ γ hb hd hS hv hq η0 η1 δ0 δ1 hk hJ hγ hl hM
  obtain ⟨r, g, R', e, P16, pP, f1, f2, f3, f4, g1, g2, g3, f5, f6⟩ :=
    lf_setup (Q0 := Q0) (show 2 ≤ q by omega) η0 η1 δ0 δ1 hk hJ hγ
  rw [e] at hM ⊢
  generalize PL Q0 q k J γ η δ = P at *
  have qk : 8 * q * k ≤ r := (Nat.le_mul_of_pos_right _ hJ).trans f1
  have q16 : 8 * q * 2 ≤ 8 * q * k := Nat.mul_le_mul_left _ hk
  have k16 : 8 * 2 * k ≤ 8 * q * k := Nat.mul_le_mul_right _ (by omega)
  have Jp : J ≤ r := (Nat.le_mul_of_pos_left _ (by omega)).trans f1
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hr : 32 ≤ r := by omega
  have r32 : (32 : ℝ) ≤ r := by exact_mod_cast hr
  have r3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) _
  have r4 : 32 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr _
  have rp : 1000 * r ≤ r ^ 5 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (by omega)
  have qk' : 4 * (2 * r ^ 3) * (2 * k) ≤ r ^ 5 :=
    calc _ = 1 * (16 * k) * r ^ 3 := by ring
      _ ≤ r * r * r ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have hη : 1 / (r : ℝ) ≤ η / J := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left δ1 (show 0 ≤ η * r by positivity)]
  have hδ : 256 * (1 / (r : ℝ)) ≤ δ := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left η1 (show 0 ≤ δ * r by positivity)]
  obtain ⟨p, hp⟩ : ∃ p, p = r ^ 5 := ⟨_, rfl⟩
  rw [← hp] at rp qk'
  have hp' : (p : ℝ) = r ^ 5 := by exact_mod_cast hp
  have rp' : 1000 * (r : ℝ) ≤ p := by exact_mod_cast rp
  have p8 : 8 * (r : ℝ) ^ 2 ≤ p := by
    have : (32 : ℝ) ^ 3 ≤ r ^ 3 := by gcongr
    rw [hp']; nlinarith [sq_nonneg (r : ℝ)]
  have p1 : (1 : ℝ) ≤ p := by linarith
  have pw : ∀ a b : ℕ, 15 * a ≤ b → (p : ℝ) ^ a ≤ P ^ b := fun a b hab =>
    calc (p : ℝ) ^ a ≤ ((P ^ 3) ^ 5) ^ a := by rw [hp']; gcongr
      _ = P ^ (15 * a) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hab
  have rr : r ^ r ≤ p ^ p := (Nat.pow_le_pow_left (show r ≤ p by omega) r).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have G1 : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow (by norm_num) (by linarith)
  have hg : 1 ≤ g := by exact_mod_cast G1.trans g1
  have pp1 : p ^ 52 ≤ p ^ (1400 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have pp0 : 1 ≤ p ^ (1400 * k) := Nat.one_le_pow _ _ (by omega)
  have t0a : p ^ (1400 * k) ≤ (1 + Q0) * p ^ (1400 * k) := Nat.le_mul_of_pos_left _ (by omega)
  have t0b : 1 + Q0 ≤ (1 + Q0) * p ^ (1400 * k) := Nat.le_mul_of_pos_right _ pp0
  set B : ℝ := (1 + Q0) * ((1 + R' : ℕ) : ℝ) ^ J with hB
  have B0 : 0 ≤ B := by positivity
  have tB : (((1 + Q0) * p ^ (1400 * k) * (1 + R') ^ J : ℕ) : ℝ) = B * p ^ (1400 * k) := by
    rw [hB]; push_cast; ring
  have t2 : (1 + Q0) * p ^ (1400 * k) * (1 + R') ^ J ≤ p ^ (3 * p) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (f5.trans rr))
      (Nat.pow_le_pow_left (show 1 + R' ≤ p by omega) J)).trans (by
      rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
  generalize (1 + Q0) * p ^ (1400 * k) = t0 at tB t2 t0a t0b
  have tj : ∀ j ≤ J, t0 ≤ t0 * (1 + R') ^ j ∧ t0 * (1 + R') ^ j ≤ t0 * (1 + R') ^ J := fun j hj =>
    ⟨Nat.le_mul_of_pos_right _ (by positivity), Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)⟩
  have t11 := (tj J le_rfl).1
  generalize t0 * (1 + R') ^ J = t1 at tB t2 tj t11
  have core := fun t : ℕ => fun (ht : t0 ≤ t ∧ t ≤ t1) => by
    have hn := num_parL (Q0 := Q0) (qS := qS) (v := r ^ 3) (q := 2 * r ^ 3) (k0 := k) (t := t)
      (u := t * R') (g := g) (p := p) (by omega) (by omega) (by omega) (by omega) qk' (by omega)
      (by omega) (ht.2.trans t2) hg (g3.trans rr)
      (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right t (show 1 + R' ≤ p by omega)))
      (ad := False) le_rfl (by simp)
    have hh := sc.fin_hyp hn
      ⟨hb.gen, hb.sign, fun a m s => (hb.ver a m s).mono (show v ≤ r ^ 3 by omega)⟩
      (show qS + r ^ 3 ≤ 2 * r ^ 3 by omega) False.elim
    exact sc.stage_core hn r32 hp' hη ((div_le_self η0.le J1).trans (by linarith)) (by
        refine le_of_mul_le_mul_left (le_trans ?_ hn.t1) (by positivity)
        rw [← pow_add]
        have : ((p ^ (1400 * k) : ℕ) : ℝ) ≤ (t : ℕ) := Nat.cast_le.2 (t0a.trans ht.1)
        rw [Nat.cast_pow] at this
        exact (pow_le_pow_right₀ p1 (show 52 + (600 * (2 * k) + 4) ≤ 1400 * k by omega)).trans this)
      (v0 := v) (N := 2 * t1) (Θ' := g * t1 * p ^ (120 * k + 59))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht.2)) hb (Nat.cast_le.2 (by omega))
      (Nat.cast_pow _ _) (show 2 * t ≤ _ by omega) id fun tok => H X Y M R0 R SK PK S sc _ tok hh id
  have core' := fun j : Fin J => core _ (tj j j.2.le)
  clear core
  choose A pw' err c1 c2 c3 c4 c5 c6 using core'
  haveI : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  obtain ⟨F, hF, hw⟩ := sc.rep _ (Law.unif (Fin J)) A pw' Q0 qS v (2 * t1)
    (2 * t1 * (g * t1 * p ^ (120 * k + 59) * p ^ (600 * (2 * k) + 7))) p
    (p ^ (600 * (2 * k) + 1) / Fintype.card M) hb (by positivity) c1 c2 c3
  set el := 1 / ((g : ℝ) * p ^ 2) ^ k with hel
  have hA := (sc.lsA_mean t0 R' k el hb hd (by positivity) J).trans
    (lf_B hS η0 (by omega) hJ hl g1 (show v + 1 ≤ p by omega))
  have mix := sc.lf_mix (fun r0 f => (Law.unif (Fin J)).E fun j => pw' j r0 f)
    (fun r0 f => sc.lsA t0 R' k el J r0 f + (Law.unif (Fin J)).E fun j => err j r0 f)
    (η := η) (D := 9 / r ^ 2) (a := 1 / (8 * r)) p (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
    (fun r0 f => ⟨Law.E_nonneg _ fun j => (c2 j r0 f).1, Law.E_le _ fun j => (c2 j r0 f).2⟩)
    (fun r0 f => add_nonneg (sc.lsA_nonneg ..) (Law.E_nonneg _ fun j => c4 j r0 f))
    (by
      have a : (sc.EW fun r0 f => (Law.unif (Fin J)).E fun j => err j r0 f) ≤ 8 / r ^ 2 := by
        simp only [Scheme.EW, Law.E_comm _ (Law.unif (Fin J))]
        exact Law.E_le _ c5
      have b : η / 32 * (1 / (p : ℝ)) ≤ 1 / r ^ 2 :=
        (mul_le_of_le_one_left (by positivity) (by linarith)).trans
          (one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg (r : ℝ)]))
      have c : 9 / (r : ℝ) ^ 2 = 1 / r ^ 2 + 8 / r ^ 2 := by ring
      simp only [Scheme.EW, Law.E_add] at a hA ⊢
      linarith)
    (fun r0 f h => by
      have a := (Law.unif (Fin J)).E_mono (g := fun j : Fin J =>
        sc.lsG (t0 * (1 + R') ^ (j : ℕ)) (t0 * (1 + R') ^ (j : ℕ) * R') k el r0 f - η / J / 2 - err j r0 f)
        fun j => c6 j r0 f
      rw [Law.E_sub, Law.E_sub, Law.E_const] at a
      have b : ((Law.unif (Fin J)).E fun j : Fin J =>
          sc.lsG (t0 * (1 + R') ^ (j : ℕ)) (t0 * (1 + R') ^ (j : ℕ) * R') k el r0 f)
          = (∑ j ∈ range J, sc.lsG (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k el r0 f) / J := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => sc.lsG (t0 * (1 + R') ^ j) (t0 * (1 + R') ^ j * R') k el r0 f),
          sum_div]
        exact sum_congr rfl fun j _ => by simp only [Law.unif, Fintype.card_fin]; ring
      have c := div_le_div_of_nonneg_right
        (sc.lf_world (t0 := t0) k el hb (show qS + 1 ≤ q by omega) (by omega) f3 f4 r0 f h)
        (show (0 : ℝ) ≤ J by positivity)
      rw [add_div, mul_div_assoc] at c
      have d := div_le_self (sc.lsA_nonneg t0 R' k el J r0 f) J1
      have e : 2 * (1 / (8 * (r : ℝ))) = 1 / r / 4 := by field_simp; norm_num
      have z : 0 ≤ 1 / (r : ℝ) := by positivity
      linarith)
  clear c1 c2 c3 c4 c5 c6
  have NB : ((2 * t1 : ℕ) : ℝ) ≤ B * p ^ (1400 * k + 1) := by
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ p by linarith) (show 0 ≤ B * p ^ (1400 * k) by positivity)
    rw [Nat.cast_mul, tB, pow_succ, ← mul_assoc B]; push_cast; linarith
  have tN : t1 ≤ 2 * t1 := by omega
  have t1p : 0 < t1 := by omega
  generalize 2 * t1 = N at *
  have p0 : 0 < p := by omega
  have vz : v ≤ N * (g * t1 * p ^ (120 * k + 59) * p ^ (600 * (2 * k) + 7)) :=
    le_trans (le_trans (le_trans (by omega) (Nat.le_self_pow (n := 600 * (2 * k) + 7) (by omega) p))
      (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨_, _, F, ?_, ?_, hF, le_trans ?_ hw⟩
  · rw [Nat.cast_mul]
    calc _ ≤ (p : ℝ) * (B * p ^ (1400 * k + 1)) := by gcongr
      _ = B * p ^ (1400 * k + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) B0
  · have a : p * (N * (g * t1 * p ^ (120 * k + 59) * p ^ (600 * (2 * k) + 7)) + v)
        ≤ p * (p * (N * (g * t1 * p ^ (120 * k + 59) * p ^ (600 * (2 * k) + 7)))) :=
      Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.mul_le_mul_right _ (show 2 ≤ p by omega)))
    refine (Nat.cast_le.2 a).trans ?_
    push_cast
    calc _ ≤ (p : ℝ) * (p * (N * (p * 2 ^ γ * N * p ^ (120 * k + 59) * p ^ (600 * (2 * k) + 7)))) := by
          gcongr _ * (_ * (_ * (?_ * ?_ * _ * _)))
          · exact g2.trans (by gcongr; linarith)
          · exact_mod_cast tN
      _ = (p * N) ^ 2 * 2 ^ γ * p ^ (1320 * k + 67) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by positivity)
  · have c0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
    have a1 : (p : ℝ) * (p * N) * (p ^ (600 * (2 * k) + 1) / Fintype.card M) ≤ 1 / r := by
      rw [← mul_div_assoc, div_le_div_iff₀ c0 (by linarith), one_mul]
      refine le_trans ?_ hM
      calc _ ≤ (p : ℝ) * (p * (B * p ^ (1400 * k + 1))) * p ^ (600 * (2 * k) + 1) * p := by
            gcongr _ * (_ * ?_) * _ * ?_; linarith
        _ = B * p ^ (2600 * k + 5) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) B0
    rw [one_div_one_div] at mix
    have a2 : 8 * (r : ℝ) * (1 / ((p : ℝ) + 1)) ≤ 1 / r := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have a3 : 8 * (r : ℝ) * (9 / r ^ 2) = 72 * (1 / r) := by field_simp; norm_num
    have a4 : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
end PlainSigFloors
#print axioms PlainSigFloors.length_floor_repeated_of
