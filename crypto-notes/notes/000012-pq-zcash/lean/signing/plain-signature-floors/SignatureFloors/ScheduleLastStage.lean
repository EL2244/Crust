-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthParameters
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} {p Θ : ℕ}

lemma fin_hyp (h : Num pa p Θ) (hb : sc.Bounds pa.Q0 pa.qS pa.v) (hq : pa.qS + pa.v ≤ pa.q)
    (had : pa.ad → pa.k ≤ pa.u ∧ pa.u ≤ pa.t ∧ ∀ pk, (((sc.RV pk).card : ℝ) + 2)
      ^ (pa.Q0 + (pa.q + 1) * (pa.t - pa.u)) ≤ Real.exp pa.ha) : sc.Hyp pa := by
  have p0 := h.p0
  have c2 := h.c2pos
  have m0 := h.m0
  have Θ0 := h.Θ0
  refine ⟨hb, hq, by exact_mod_cast h.v1, by exact_mod_cast h.k1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.θ0, h.el, h.k0, h.ha0, had⟩
  · exact_mod_cast h.k16.trans ((h.pw (by norm_num)).trans h.m13)
  · have : (0 : ℝ) < pa.S := by rw [h.S]; positivity
    exact_mod_cast this
  · have : (0 : ℝ) < pa.N := by rw [h.N]; positivity
    exact_mod_cast this
  · rw [h.eL]; positivity
  · rw [h.e2]; positivity
  · rw [h.e3]; positivity
  · rw [h.dl]; positivity
  · rw [h.dl, div_le_one (by positivity)]; exact one_le_pow₀ h.p1
  · rw [h.bb]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.u1) (one_le_pow₀ h.p1)
  · rw [h.L]; positivity

/-- A schedule, a last stage and a part with few bad tests. -/
lemma fin_pick (h : Num pa p Θ) (H : ∀ tok, sc.HitSumLe pa tok ∧ sc.LNext pa tok ∧ sc.LTokens pa tok) :
    ∃ (tok : Finset ℕ) (s : Fin pa.S) (c : Fin pa.np), ∑ i, sc.Hit (sc.St pa tok s) s (c, i)
      + pa.mp * sc.unop (sc.St pa tok s) ≤ pa.mp * (1 / p) / 12 := by
  have p0 := h.p0
  have m0 := h.m0
  have θ0 := h.θ0
  have θt := h.θth
  have hit0 : ∀ tok (s : Fin pa.S), 0 ≤ ∑ j, sc.Hit (sc.St pa tok s) s j := fun tok s =>
    sum_nonneg fun _ _ => Law.E_nonneg _ fun _ => ind_nonneg _
  have bad0 : ∀ tok (s : Fin pa.S), 0 ≤ sc.Ef pa fun ω ρ => ind (sc.badTok (sc.St pa tok s) s ω ρ) :=
    fun tok s => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
  obtain ⟨tok, s, a1, a2, -, a4, a5⟩ := ls_select (p ^ 9) pa.k (by exact_mod_cast pow_pos p0 9) pa.S
    (by have : ((pa.k : ℝ) + 1) * p ^ 9 ≤ pa.S := by
          rw [h.S, pow_succ' (n := 9)]; gcongr; exact h.k1p
        exact_mod_cast this)
    (fun tok s => ∑ j, sc.Hit (sc.St pa tok s) s j
      + pa.m * sc.Ef pa fun ω ρ => ind (sc.badTok (sc.St pa tok s) s ω ρ)) (pa.m * (14 / p ^ 4))
    (fun tok s => add_nonneg (hit0 tok s) (mul_nonneg m0.le (bad0 tok s)))
    (fun tok tok' s e => by simp only [sc.St_prefix s e])
    (fun tok ht => by
      rw [sum_add_distrib, ← mul_sum]
      exact (add_le_add ((H tok).1 (p ^ 2) (1 / p ^ 59) ht h.condJ (by positivity)
        (h.cond3.trans (by linarith)) h.condD (h.cond2.trans (by linarith)))
        (mul_le_mul_of_nonneg_left ((H tok).2.1 (p ^ 2) h.condJ h.cond3 h.cond2) m0.le)).trans h.hits)
    pa.k le_rfl
  have u1 := (H tok).2.2 s s.2.le a1 a2
  have u2 : ∑ x : Fin pa.S, ind ((x : ℕ) ∈ tok) *
      (sc.Ef pa fun ω ρ => ind (sc.badTok (sc.St pa tok x) x ω ρ)) ≤ pa.k * (14 / p ^ 4) := by
    calc _ ≤ ∑ x : Fin pa.S, ind ((x : ℕ) ∈ tok) * (14 / (p : ℝ) ^ 4) := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : (x : ℕ) ∈ tok
          · refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ m0) (ind_nonneg _)
            linarith [a5 x hx, hit0 tok x]
          · simp [ind_neg hx]
      _ ≤ _ := by
          rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun n => ind (n ∈ tok)), ← a1]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have e : ∀ s, ind (s ∈ tok) = if s ∈ tok then (1 : ℝ) else 0 := fun s => by
            by_cases hs : s ∈ tok <;> simp [ind, hs]
          simp only [e, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_le_card inter_subset_right
  have hn : 0 < pa.np := by
    have : (0 : ℝ) < pa.np := by rw [h.np]; positivity
    exact_mod_cast this
  obtain ⟨c, -, hz⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin pa.np)))
    (f := fun c => ∑ i, sc.Hit (sc.St pa tok s) s (c, i)) (g := fun _ => pa.mp * (14 / p ^ 4))
    ⟨⟨0, hn⟩, mem_univ _⟩ (by
      rw [← Fintype.sum_prod_type]
      refine ((le_add_of_nonneg_right (mul_nonneg m0.le (bad0 tok s))).trans a4).trans_eq ?_
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h.m, h.np]; ring)
  refine ⟨tok, s, c, (add_le_add hz (mul_le_mul_of_nonneg_left
    (u1.trans (add_le_add u2 h.bTok)) (by positivity))).trans ?_⟩
  rw [← mul_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ = (pa.k + 1) * (14 / (p : ℝ) ^ 4) + 1 / p ^ 3 := by ring
    _ ≤ p * (14 / (p : ℝ) ^ 4) + 1 / p ^ 3 := by gcongr; exact h.k1p
    _ = 1 / p / (p ^ 2 / 15) := by field_simp; ring
    _ ≤ _ := by gcongr; nlinarith [h.p32]

lemma fin_gd (h : Num pa p Θ) (hγ : 1 / p ≤ sc.gam pa)
    (H : ∀ tok, sc.HitSumLe pa tok ∧ sc.LNext pa tok ∧ sc.LTokens pa tok ∧ sc.LCodeScaled pa tok ∧ sc.LCode pa tok ∧ sc.LR pa tok) :
    ∃ (tok : Finset ℕ) (s : Fin pa.S), sc.gam pa / 12 ≤
      (sc.PO pa).E fun ω => ind (sc.Gd (sc.St pa tok s) s (1 / p ^ (1000 * pa.k)) ω) := by
  have p0 := h.p0
  have l1 := h.log1
  have k1 := h.k1
  have mp1 := h.mp1
  obtain ⟨tok, s, c, hz⟩ := sc.fin_pick h fun tok => ⟨(H tok).1, (H tok).2.1, (H tok).2.2.1⟩
  obtain ⟨-, -, -, h6, h7, -⟩ := H tok
  obtain ⟨cd, hcd⟩ := h6 s c (1 / p ^ 54) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ h.p1)
  set γ := sc.gam pa with hγd
  have g0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  set w := (pa.k : ℝ) * Real.log p with hw
  have wl : Real.log p ≤ w := le_mul_of_one_le_left (by linarith) k1
  have lg : -(2 * w) ≤ Real.log (γ / 2) := by
    have : Real.log (1 / (p : ℝ) ^ 2) ≤ Real.log (γ / 2) := by
      refine Real.log_le_log (by positivity) ?_
      calc _ = 1 / (p : ℝ) / p := by field_simp
        _ ≤ _ := by gcongr; linarith [h.p32]
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this; linarith
  have H7 := h7 s c _ (1000 * w) cd hcd g0 (by linarith)
  have e : Real.exp (-(1000 * w)) = 1 / p ^ (1000 * pa.k) := by
    rw [Real.exp_neg, one_div, show 1000 * w = (1000 * pa.k : ℕ) * Real.log p by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log p0]
  rw [e, ← hγd] at H7
  have m1 : pa.mp * ((pa.v : ℝ) * pa.nw / (pa.t + 1)) ≤ pa.mp * (γ / 12) := by
    refine mul_le_mul_of_nonneg_left (h.meet.trans ?_) (by positivity)
    calc _ = 1 / (p : ℝ) / p ^ 2 := by field_simp
      _ ≤ _ := by gcongr; nlinarith [h.p32]
  have m2 := mul_le_mul_of_nonneg_left hγ (show (0 : ℝ) ≤ pa.mp by positivity)
  have m3 : pa.mp * γ / 6 * (998 * w) ≤ (pa.mp * γ / 3 - pa.mp * (pa.v * pa.nw / (pa.t + 1))
      - ∑ i, sc.Hit (sc.St pa tok s) s (c, i) - pa.mp * sc.unop (sc.St pa tok s)) * (1000 * w + Real.log (γ / 2)) := by
    have : 0 ≤ pa.mp * γ := by positivity
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have m4 : pa.mp * γ ≤ pa.mp * γ * w := le_mul_of_one_le_right (by positivity) (by linarith)
  have m5 : 0 ≤ pa.mp * γ := by positivity
  have hc : sc.cost pa (1 / p ^ 54) ≤ 71 * (pa.mp * γ * w) := by
    have := mul_le_mul_of_nonneg_left h.cK.2 (show 0 ≤ pa.mp * γ / 3 by positivity)
    rw [cost, ← hγd]
    linarith [h.cA, h.cB]
  refine ⟨tok, s, le_of_mul_le_mul_left (a := pa.mp * (1000 * w)) (le_trans ?_ H7)
    (mul_pos (by linarith) (by linarith))⟩
  linarith

lemma fin_core (h : Num pa p Θ) (hγ : 1 / p ≤ sc.gam pa)
    (H : ∀ tok, sc.HitSumLe pa tok ∧ sc.LNext pa tok ∧ sc.LTokens pa tok ∧ sc.LCodeScaled pa tok ∧ sc.LCode pa tok ∧ sc.LR pa tok)
    (hM : ((pa.t + pa.nw : ℕ) : ℝ) * p ^ (1000 * pa.k + 4) ≤ Fintype.card M) :
    ∃ (T : ℕ) (A : PK → Early X Y M S), (T : ℝ) ≤ (pa.t + pa.nw : ℕ) * (Θ * p ^ (1000 * pa.k + 7)) ∧
      (∀ k, (A k).Plain ∧ (A k).Calls (pa.t + pa.nw) T) ∧ 1 / p ^ (1000 * pa.k + 4) ≤ sc.adv A := by
  have p0 := h.p0
  have hk : 1 ≤ pa.k := by exact_mod_cast h.k1
  have t1 : (1 : ℝ) ≤ pa.t := h.mp1.trans (h.mpm.trans (h.mnw.trans h.nwt))
  obtain ⟨tok, s, hs⟩ := sc.fin_gd h hγ H
  have Θ0 := h.Θ0
  obtain ⟨A, hA, hw⟩ := (H tok).2.2.2.2.2 s (1 / p ^ (1000 * pa.k)) (pa.t * p ^ (1000 * pa.k + 6))
    ((pa.t + pa.nw) * (Θ * p ^ (21 * pa.k + 82))) (by positivity)
    (by have : (0 : ℝ) < pa.t * p ^ (1000 * pa.k + 6) := by positivity
        exact_mod_cast this) (by push_cast; exact h.T0)
  refine ⟨_, A, ?_, hA, le_trans ?_ hw⟩
  · push_cast
    set I : ℝ := pa.t + pa.nw
    have tI : (pa.t : ℝ) ≤ I := le_add_of_nonneg_right (by positivity)
    set z := Θ * (p : ℝ) ^ (1000 * pa.k + 6) with hz
    have zz : (p : ℝ) ^ (1000 * pa.k + 6) ≤ z := le_mul_of_one_le_left (by positivity) Θ0
    have pz : (p : ℝ) ≤ z := (le_self_pow₀ h.p1 (by omega)).trans zz
    have I0 : 0 ≤ I := by positivity
    calc _ ≤ I * z + I * z + I * z + I * z := by
          gcongr _ * ?_ + _ * ?_ + ?_ * ?_ + ?_
          · linarith [h.v1p]
          · exact mul_le_mul_of_nonneg_left (h.pw (by omega)) (by positivity)
          · exact h.qp.trans (pz.trans (le_mul_of_one_le_left (by positivity) (t1.trans tI)))
      _ = I * z * 4 := by ring
      _ ≤ I * z * p := by gcongr; linarith [h.p32]
      _ = _ := by rw [hz]; ring
  · push_cast at hM ⊢
    have c0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
    have a1 : ((pa.t : ℝ) + pa.nw) / Fintype.card M ≤ 1 / p ^ (1000 * pa.k + 4) := by
      rw [div_le_div_iff₀ c0 (by positivity), one_mul]; exact hM
    have a2 : (pa.q : ℝ) * pa.d / (pa.t * p ^ (1000 * pa.k + 6)) ≤ 1 / p ^ (1000 * pa.k + 4) := by
      calc _ ≤ (p : ℝ) * (p * pa.t) / (pa.t * p ^ (1000 * pa.k + 6)) := by
            gcongr ?_ * ?_ / _; exacts [h.qp, h.d]
        _ = _ := by field_simp; ring
    have a3 : 3 * (1 / (p : ℝ) ^ (1000 * pa.k + 4)) ≤ 1 / p ^ (1000 * pa.k) / 4 * (1 / p / 12) := by
      calc _ ≤ (p : ℝ) ^ 3 / 48 * (1 / p ^ (1000 * pa.k + 4)) := by
            gcongr
            have := h.pw (show 2 ≤ 3 by norm_num); nlinarith [h.p32]
        _ = _ := by field_simp; ring
    have a4 := mul_le_mul_of_nonneg_left ((show 1 / (p : ℝ) / 12 ≤ _ by gcongr).trans hs)
      (show (0 : ℝ) ≤ 1 / p ^ (1000 * pa.k) / 4 by positivity)
    linarith
end Scheme
end

end PlainSigFloors
