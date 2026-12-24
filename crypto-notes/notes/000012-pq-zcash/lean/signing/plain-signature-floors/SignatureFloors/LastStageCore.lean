-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthRepetition
import SignatureFloors.ScheduleLastStage
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} {p Θ : ℕ}

set_option maxHeartbeats 800000 in
lemma stage_gd (h : Num pa p Θ) {r η : ℝ} (r32 : 32 ≤ r) (hr : (p : ℝ) = r ^ 5) (hη : 1 / r ≤ η)
    (η1 : η ≤ 1) (hmp : (p : ℝ) ^ (600 * pa.k + 4) ≤ pa.mp)
    (H : ∀ tok, sc.HitSumLe pa tok ∧ sc.LNext pa tok ∧ sc.LTokens pa tok ∧ sc.LCodeScaledK pa tok ∧ sc.LCodeK pa tok ∧ sc.LRK pa tok) :
    ∃ (tok : Finset ℕ) (s : Fin pa.S), ((sc.PO pa).E fun ω => ind (sc.E0 η ω ∧
      ¬ sc.GdK (sc.St pa tok s) s (1 / p ^ (600 * pa.k)) (p ^ (600 * pa.k + 1) * pa.q) ω))
      ≤ 7 / r ^ 2 := by
  have p0 := h.p0
  have l1 := h.log1
  have k1 := h.k1
  have mp1 := h.mp1
  have r0 : 0 < r := by linarith
  have η0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have r4 : (32 : ℝ) ^ 4 ≤ r ^ 4 := by gcongr
  have pη : 44 * (1 / (p : ℝ)) ≤ η := by
    refine le_trans ?_ hη
    rw [hr, mul_one_div, div_le_div_iff₀ (by positivity) r0]; nlinarith
  have ip : 0 < 1 / (p : ℝ) := by positivity
  obtain ⟨tok, s, c, hz⟩ := sc.fin_pick h fun tok => ⟨(H tok).1, (H tok).2.1, (H tok).2.2.1⟩
  obtain ⟨-, -, -, h6, h7, -⟩ := H tok
  obtain ⟨cd, xx, hcd⟩ := h6 s c (1 / p ^ 54) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ h.p1)
  obtain ⟨κ0, κ1⟩ := h.cK
  have cA := h.cA
  have cB := h.cB
  generalize kap pa (1 / (p : ℝ) ^ 54) = κ at hcd κ0 κ1
  generalize 3 * (1 / (p : ℝ) ^ 54) * pa.d + 1 = A0 at hcd cA
  generalize bx pa = Bx at hcd cB
  set w := (pa.k : ℝ) * Real.log p with hw
  have wl : Real.log p ≤ w := le_mul_of_one_le_left (by linarith) k1
  have wk : (pa.k : ℝ) ≤ w := le_mul_of_one_le_right (by linarith) l1
  have mi : 0 < pa.mp * (1 / (p : ℝ)) := by positivity
  have mw : pa.mp * (1 / (p : ℝ)) ≤ pa.mp * (1 / p) * w := le_mul_of_one_le_right mi.le (by linarith)
  have lg : -(2 * w) ≤ Real.log (η / 2) := by
    have : Real.log (1 / (p : ℝ)) ≤ Real.log (η / 2) := Real.log_le_log ip (by linarith)
    rw [one_div, Real.log_inv] at this
    linarith
  have big : (p : ℝ) ^ (600 * pa.k + 3) ≤ η * pa.mp := by
    calc _ = 1 / (p : ℝ) * p ^ (600 * pa.k + 4) := by field_simp; ring
      _ ≤ _ := mul_le_mul (by linarith) hmp (by positivity) η0.le
  have pm : (p : ℝ) ≤ η * pa.mp := (le_self_pow₀ h.p1 (by omega)).trans big
  have em : 0 < η * pa.mp := by positivity
  have p96 : (96 : ℝ) ≤ p := by rw [hr]; nlinarith
  have H7 := h7 s c A0 κ Bx (600 * w) η (192 * w) p (p ^ (600 * pa.k + 1) * pa.q) cd xx hcd η0 η1 κ0
    (by linarith) (by
      refine le_trans ?_ big
      push_cast
      calc _ ≤ (p : ℝ) * (p ^ (600 * pa.k + 1) * p) := by gcongr; exact_mod_cast h.qp
        _ = _ := by ring) (by linarith) (by
      have a1 := mul_le_mul_of_nonneg_left (show 1 + (pa.k : ℝ) ≤ 2 * w by linarith) em.le
      have a2 := mul_le_mul_of_nonneg_left pη (show 0 ≤ pa.mp * w from mul_nonneg (by linarith) (by linarith))
      have a3 : η * pa.mp ≤ η * pa.mp * w := le_mul_of_one_le_right em.le (by linarith)
      linarith)
  have e : Real.exp (-(600 * w)) = 1 / p ^ (600 * pa.k) := by
    rw [Real.exp_neg, one_div, show 600 * w = (600 * pa.k : ℕ) * Real.log p by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log p0]
  rw [e] at H7
  refine ⟨tok, s, H7.trans ?_⟩
  have t1 : Real.exp (-(η * pa.mp / 24)) ≤ 24 / p := by
    refine (exp_neg_le_inv (by positivity)).trans ?_
    rw [one_div_div]; gcongr
  have t4 := exp_neg_le_inv p0
  have t2 : 96 * (pa.mp * (pa.v * pa.nw / (pa.t + 1)) + ∑ i, sc.Hit (sc.St pa tok s) s (c, i)
      + pa.mp * sc.unop (sc.St pa tok s)) / (η * pa.mp)
      ≤ 9 * r / p := by
    have a : pa.mp * ((pa.v : ℝ) * pa.nw / (pa.t + 1)) ≤ pa.mp * (1 / p / 96) := by
      refine mul_le_mul_of_nonneg_left (h.meet.trans ?_) (by positivity)
      calc _ = 1 / (p : ℝ) / p ^ 2 := by field_simp
        _ ≤ _ := by gcongr; nlinarith
    calc _ ≤ 9 * (pa.mp * (1 / p)) / (1 / r * pa.mp) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by gcongr)
      _ = _ := by field_simp
  have t3 : Bx / (η * pa.k * pa.mp) ≤ 220 * r ^ 2 / p := by
    have lp : Real.log p ≤ 5 * r := by
      rw [hr, Real.log_pow]; have := Real.log_le_sub_one_of_pos r0; push_cast; linarith
    have a : pa.mp * (1 / (p : ℝ)) * w ≤ pa.mp * (1 / p) * (pa.k * (5 * r)) := by rw [hw]; gcongr
    calc _ ≤ 44 * (pa.mp * (1 / p) * (pa.k * (5 * r))) / (1 / r * pa.k * pa.mp) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by gcongr)
      _ = _ := by field_simp; ring
  refine (add_le_add (add_le_add (add_le_add t1 t2) t3) t4).trans ?_
  rw [← add_div, ← add_div, ← add_div, hr, show 7 / r ^ 2 = 7 * r ^ 3 / r ^ 5 by field_simp]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left r32 (sq_nonneg r)]

set_option maxHeartbeats 800000 in
lemma stage_core (h : Num pa p Θ) {r η : ℝ} (r32 : 32 ≤ r) (hr : (p : ℝ) = r ^ 5) (hη : 1 / r ≤ η)
    (η1 : η ≤ 1) (hmp : (p : ℝ) ^ (600 * pa.k + 4) ≤ pa.mp) {v0 N Θ' : ℕ} (hΘ : Θ ≤ Θ')
    (hb : sc.Bounds pa.Q0 pa.qS v0) (hv0 : (v0 : ℝ) ≤ r) (hv : (pa.v : ℝ) = r ^ 3)
    (hN : 2 * pa.t ≤ N) (had : ¬ pa.ad)
    (H : ∀ tok, sc.HitSumLe pa tok ∧ sc.LNext pa tok ∧ sc.LTokens pa tok ∧ sc.LCodeScaledK pa tok ∧ sc.LCodeK pa tok ∧ sc.LRK pa tok) :
    ∃ (A : PK → Early X Y M S) (pw err : R0 → (X → Y) → ℝ),
      (∀ k, (A k).Plain ∧ (A k).Calls N (N * (Θ' * p ^ (600 * pa.k + 7)))) ∧
      (∀ r0 f, 0 ≤ pw r0 f ∧ pw r0 f ≤ 1) ∧
      (∀ r0 f (ms : List M), pw r0 f - (ms.length + N) * (p ^ (600 * pa.k + 1) / Fintype.card M)
        ≤ sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (A (sc.pk r0 f)) ms) ∧
      (∀ r0 f, 0 ≤ err r0 f) ∧ sc.EW err ≤ 8 / r ^ 2 ∧
      ∀ r0 f, sc.lsG pa.t pa.u pa.k0 pa.el r0 f - η / 2 - err r0 f ≤ pw r0 f := by
  have Θ0 := h.Θ0
  have hΘ' : (Θ : ℝ) ≤ Θ' := by exact_mod_cast hΘ
  have p0 := h.p0
  have r0' : 0 < r := by linarith
  have η0 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hk : 1 ≤ pa.k := by exact_mod_cast h.k1
  have t1 : (1 : ℝ) ≤ pa.t := h.mp1.trans (h.mpm.trans (h.mnw.trans h.nwt))
  have IN : pa.t + pa.nw ≤ N := by
    have : pa.nw ≤ pa.t := by exact_mod_cast h.nwt
    omega
  have IN' : (pa.t : ℝ) + pa.nw ≤ N := by exact_mod_cast IN
  have ε1 : 1 / (p : ℝ) ^ (600 * pa.k) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ h.p1
  obtain ⟨tok, s, hs⟩ := sc.stage_gd h r32 hr hη η1 hmp H
  obtain ⟨A, succ, hA, h01, hw, hf⟩ := (H tok).2.2.2.2.2 s (1 / p ^ (600 * pa.k)) (1 / p ^ (600 * pa.k + 3)) v0
    (p ^ (600 * pa.k + 1)) (pa.t * p ^ (600 * pa.k + 5))
    ((pa.t + pa.nw) * (Θ * p ^ (21 * pa.k + 82))) hb (by positivity) ε1 (by positivity)
    (by have : (0 : ℝ) < pa.t * p ^ (600 * pa.k + 5) := by positivity
        exact_mod_cast this) (by push_cast; exact h.T0)
  refine ⟨A, fun r0 f => (Law.pi fun _ => sc.cellLaw pa.k pa.v).E fun c => succ (r0, f, c),
    fun r0 f => (Law.pi fun _ => sc.cellLaw pa.k pa.v).E fun c =>
      ind (sc.E0 (pa := pa) η (r0, f, c)) * (1 - succ (r0, f, c)),
    fun k => ⟨(hA k).1, (rp_monoN (hA k).2 IN).mono ?_⟩,
    fun _ _ => ⟨Law.E_nonneg _ fun _ => (h01 _).1, Law.E_le _ fun _ => (h01 _).2⟩,
    fun r0 f ms => le_trans ?_ (hw r0 f ms),
    fun _ _ => Law.E_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (sub_nonneg.2 (h01 _).2), ?_,
    fun r0 f => ?_⟩
  · rw [← Nat.cast_le (α := ℝ)]
    push_cast
    have tI : (pa.t : ℝ) ≤ N := le_trans (le_add_of_nonneg_right (by positivity)) IN'
    set z := Θ' * (p : ℝ) ^ (600 * pa.k + 6) with hz
    have zz : (p : ℝ) ^ (600 * pa.k + 6) ≤ z := le_mul_of_one_le_left (by positivity) (Θ0.trans hΘ')
    have pz : (p : ℝ) ≤ z := (le_self_pow₀ h.p1 (by omega)).trans zz
    calc _ ≤ N * z + N * z + N * z + N * z := by
          gcongr ?_ * ?_ + ?_ * ?_ + ?_ * ?_ + ?_
          · linarith [h.v1p]
          · exact mul_le_mul hΘ' (h.pw (by omega)) (by positivity) (by positivity)
          · exact (h.pw (by omega)).trans zz
          · calc _ ≤ (p : ℝ) ^ (600 * pa.k + 1) * p := by gcongr; exact_mod_cast h.qp
              _ ≤ z := by rw [← pow_succ]; exact (h.pw (by omega)).trans zz
              _ ≤ _ := le_mul_of_one_le_left (by positivity) (t1.trans tI)
      _ = N * z * 4 := by ring
      _ ≤ N * z * p := by gcongr; linarith [h.p32]
      _ = _ := by rw [hz]; ring
  · rw [mul_div_assoc]; push_cast; gcongr
  · have e := sc.PO_E (pa := pa) fun ω => ind (sc.E0 η ω) * (1 - succ ω)
    refine e.symm.le.trans ?_
    refine (Law.E_mono _ fun ω => ?_).trans ((Law.E_add _ _ _).le.trans ((add_le_add hs hf).trans ?_))
    · have := h01 ω
      by_cases g : sc.GdK (sc.St pa tok s) s (1 / p ^ (600 * pa.k)) (p ^ (600 * pa.k + 1) * pa.q) ω <;>
        by_cases g' : sc.E0 η ω <;> simp only [ind, g, g', not_true, not_false_iff, and_true,
          and_false, if_true, if_false] <;> linarith [this.1, this.2]
    · have a1 : (1 - 1 / (p : ℝ) ^ (600 * pa.k)) ^ p ^ (600 * pa.k + 1) ≤ 1 / p := by
        have b := a_pow_le (a := 1 / (p : ℝ) ^ (600 * pa.k)) (by positivity) ε1 (p ^ (600 * pa.k + 1))
        refine le_of_mul_le_mul_left (b.trans ?_) (by positivity)
        rw [one_div_mul_one_div, ← pow_succ]; push_cast
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have a2 : (v0 : ℝ) / (2 * pa.v) ≤ 1 / (2 * r ^ 2) := by
        calc _ ≤ r / (2 * r ^ 3) := by rw [hv]; gcongr
          _ = _ := by field_simp
      have a3 : ((p ^ (600 * pa.k + 1) : ℕ) : ℝ) * pa.q * (1 / p ^ (600 * pa.k + 3)) ≤ 1 / p := by
        push_cast
        calc _ ≤ (p : ℝ) ^ (600 * pa.k + 1) * p * (1 / p ^ (600 * pa.k + 3)) := by gcongr; exact_mod_cast h.qp
          _ = _ := by field_simp; ring
      have a4 : (pa.d : ℝ) / (1 / p ^ (600 * pa.k + 3) * ((pa.t * p ^ (600 * pa.k + 5) : ℕ) : ℝ))
          ≤ 1 / p := by
        push_cast
        calc _ ≤ (p : ℝ) * pa.t / (1 / p ^ (600 * pa.k + 3) * (pa.t * p ^ (600 * pa.k + 5))) := by
              gcongr ?_ / _; exact h.d
          _ = _ := by field_simp; ring
      have a5 : 1 / (p : ℝ) ≤ 1 / r ^ 2 / 6 := by
        have : (32 : ℝ) ^ 3 ≤ r ^ 3 := by gcongr
        rw [hr, div_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg r])
      have a6 : 8 / r ^ 2 = 8 * (1 / r ^ 2) := by ring
      have a7 : 1 / (2 * r ^ 2) = 1 / r ^ 2 / 2 := by field_simp
      have a8 : 7 / r ^ 2 = 7 * (1 / r ^ 2) := by ring
      linarith
  · rw [← sc.ls_bridge pa had, sub_le_iff_le_add, ← Law.E_add, sub_le_iff_le_add,
      ← (Law.pi fun _ : pa.Idx => sc.cellLaw pa.k pa.v).E_const (η / 2), ← Law.E_add]
    refine Law.E_mono _ fun c => ?_
    have n1 : (sc.rho.E fun ρ => ind (sc.good (pa := pa) (r0, f, c) ρ)) ≤ 1 :=
      Law.E_le _ fun _ => ind_le_one _
    by_cases g : sc.E0 (pa := pa) η (r0, f, c)
    · rw [ind_pos g]; linarith
    · rw [ind_neg g]
      have g2 := not_le.1 g
      linarith [(h01 (r0, f, c)).1]
end Scheme
end PlainSigFloors
