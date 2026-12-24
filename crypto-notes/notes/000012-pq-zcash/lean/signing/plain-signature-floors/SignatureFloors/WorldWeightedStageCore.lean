-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldMixingTail
import SignatureFloors.WorldGrowthSplit
import SignatureFloors.WorldRepeatedTryTouch
import SignatureFloors.WorldRepeatedTryForger
import SignatureFloors.WorldForgerRepetition
import SignatureFloors.WorldForgerHypotheses
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} {p : ℕ}

set_option maxHeartbeats 800000 in
lemma stage_gd (h : Num pa p) {r η : ℝ} (r32 : 32 ≤ r) (hr : (p : ℝ) = r ^ 5) (hη : 1 / r ≤ η)
    (η1 : η ≤ 1) (hmp : (p : ℝ) ^ (600 * pa.k + 4) ≤ pa.mp) {D : ℝ} (D0 : 0 ≤ D)
    (hD : ∀ w, (Tilt.law : Law (R0 × (X → Y))).p w ≤ D * sc.WU.p w) (t4 : Real.exp (-p) * D ≤ 1 / p)
    (h5 : sc.HitSumLe pa) (h6 : sc.LCodeScaledK pa)
    (h7 : sc.LCodeK pa) : ∃ s : Fin pa.S, ((sc.PO pa).E fun ω => ind (sc.E0 η ω ∧
      ¬ sc.GdK (sc.St pa s) s (1 / p ^ (600 * pa.k)) (p ^ (600 * pa.k + 1) * pa.q) ω))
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
  have H5 := (h5 (p ^ 2) (1 / p ^ 43) h.condJ (by positivity) h.cond3 h.condD h.cond2).trans h.hits
  have hS : 0 < pa.S := by
    have : (0 : ℝ) < pa.S := by rw [h.S]; positivity
    exact_mod_cast this
  have hn : 0 < pa.np := by
    have : (0 : ℝ) < pa.np := by rw [h.np]; positivity
    exact_mod_cast this
  obtain ⟨⟨s, c⟩, -, hz⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin pa.S × Fin pa.np)))
    (f := fun z => ∑ i, sc.Hit (sc.St pa z.1) z.1 (z.2, i)) (g := fun _ => pa.mp * (1 / p) / 12)
    ⟨(⟨0, hS⟩, ⟨0, hn⟩), mem_univ _⟩ (by
      simp only [Fintype.sum_prod_type] at H5 ⊢
      refine H5.trans_eq ?_
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  simp only at hz
  obtain ⟨cd, xx, hcd⟩ := h6 s c (1 / p ^ 40) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ h.p1)
  have hc := h.cost (γ := 1 / p) le_rfl
  have S1 : (1 : ℝ) ≤ pa.S := by exact_mod_cast hS
  have u0 : 0 ≤ Real.log (1 / (1 / (p : ℝ) ^ 40)) + 2 + 2 * Real.log pa.S
      + Real.log (pa.S * pa.np * pa.k / pa.dl) := by
    have a : 0 ≤ Real.log (1 / (1 / (p : ℝ) ^ 40)) := by
      rw [one_div_one_div]; exact Real.log_nonneg (one_le_pow₀ h.p1)
    have b := Real.log_nonneg S1
    have d : 0 ≤ Real.log (pa.S * pa.np * pa.k / pa.dl) := by
      rw [h.dl, h.np, div_div_eq_mul_div, div_one]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le S1 (one_le_pow₀ h.p1)) k1) (one_le_pow₀ h.p1))
    linarith
  have B0 := (Law.E_nonneg _ hcd.xx0).trans hcd.xxE
  have A00 : 0 ≤ 1 / (p : ℝ) ^ 40 * pa.d + 1 := by positivity
  rw [mul_assoc (pa.mp * (1 / (p : ℝ)) / 3)] at hc
  have κ0 := mul_nonneg (show (0 : ℝ) ≤ pa.k by positivity) u0
  generalize (pa.k : ℝ) * (Real.log (1 / (1 / (p : ℝ) ^ 40)) + 2 + 2 * Real.log pa.S
      + Real.log (pa.S * pa.np * pa.k / pa.dl)) = κ at hcd hc κ0
  generalize 1 / (p : ℝ) ^ 40 * pa.d + 1 = A0 at hcd hc A00
  generalize (pa.mp : ℝ) * pa.S * pa.k ^ 2 / (pa.np + 1) * Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2) = Bx
    at hcd hc B0
  set w := (pa.k : ℝ) * Real.log p with hw
  have wl : Real.log p ≤ w := le_mul_of_one_le_left (by linarith) k1
  have wk : (pa.k : ℝ) ≤ w := le_mul_of_one_le_right (by linarith) l1
  have mi : 0 < pa.mp * (1 / (p : ℝ)) := by positivity
  have mκ : 0 ≤ pa.mp * (1 / (p : ℝ)) / 3 * κ := by positivity
  have κ1 : κ ≤ 132 * w := le_of_mul_le_mul_left (a := pa.mp * (1 / (p : ℝ))) (by linarith) mi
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
  have H7 := h7 s c A0 κ Bx (600 * w) η (192 * w) p D (p ^ (600 * pa.k + 1) * pa.q) cd xx D0 hD hcd η0 η1 κ0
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
  refine ⟨s, H7.trans ?_⟩
  have t1 : Real.exp (-(η * pa.mp / 24)) ≤ 24 / p := by
    refine (exp_neg_le_inv (by positivity)).trans ?_
    rw [one_div_div]; gcongr
  have t2 : 96 * (pa.mp * (pa.v * pa.nw / (pa.t + 1)) + ∑ i, sc.Hit (sc.St pa s) s (c, i)) / (η * pa.mp)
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
lemma stage_core (h : Num pa p) {r η : ℝ} (r32 : 32 ≤ r) (hr : (p : ℝ) = r ^ 5) (hη : 1 / r ≤ η)
    (η1 : η ≤ 1) (hmp : (p : ℝ) ^ (600 * pa.k + 4) ≤ pa.mp) {N D : ℕ} (D1 : 1 ≤ D)
    (hD : ∀ w, (Tilt.law : Law (R0 × (X → Y))).p w ≤ D * sc.WU.p w) (t4 : Real.exp (-p) * D ≤ 1 / p)
    (hh : sc.Hyp pa) (hQ : pa.Q0 ≤ pa.t) (hN : 2 * pa.t ≤ N) :
    ∃ (A : PK → Early X Y M S) (pw err : R0 → (X → Y) → ℝ),
      (∀ k, (A k).Plain ∧ (A k).Calls N (N * p ^ (600 * pa.k + 7) * D ^ 2)) ∧
      (∀ r0 f, 0 ≤ pw r0 f ∧ pw r0 f ≤ 1) ∧
      (∀ r0 f (ms : List M), pw r0 f - (ms.length + N) * (p ^ (600 * pa.k + 1) / Fintype.card M)
        ≤ sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (A (sc.pk r0 f)) ms) ∧
      ((Tilt.law : Law (R0 × (X → Y))).E fun w => err w.1 w.2) ≤ 1 / (4 * r) ∧
      ∀ r0 f, (η ≤ sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f)) →
        1 - 2 / η * (sc.sce pa.t r0 f / pa.k) - err r0 f ≤ pw r0 f := by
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
  have hb := hh.bd
  have D1' : (1 : ℝ) ≤ D := by exact_mod_cast D1
  obtain ⟨s, hs⟩ := sc.stage_gd h r32 hr hη η1 hmp (by linarith) hD t4
    (sc.hit_sum_bound hh (sc.jump_sum_bound hh) (sc.palm_bound hh) (sc.rare_list_bound hh) (sc.bad_hit_bound hh)) (sc.lCodeScaledK hh) (Scheme.lCodeK hh)
  obtain ⟨A, succ, hA, h01, hw, hf⟩ := sc.lRK hh s (1 / p ^ (600 * pa.k)) (1 / (D * p ^ (600 * pa.k + 3)))
    (p ^ (600 * pa.k + 1)) (pa.t * p ^ (600 * pa.k + 5) * D ^ 2)
    ((pa.t + pa.nw) * p ^ (8 * pa.k + 100)) h.ee (by
      have a : ((p ^ (600 * pa.k + 1) : ℕ) : ℝ) ≤ pa.t := by
        push_cast
        exact (h.pw (by omega)).trans (hmp.trans (h.mpm.trans (h.mnw.trans h.nwt)))
      have b : p ^ (600 * pa.k + 1) ≤ pa.t + pa.nw := (Nat.cast_le.1 a).trans (Nat.le_add_right _ _)
      rw [Par.d, mul_comm]
      exact (Nat.mul_le_mul_left _ b).trans (Nat.le_add_left _ _))
    (by positivity) ε1 (by positivity)
    (by have : (0 : ℝ) < pa.t * p ^ (600 * pa.k + 5) * D ^ 2 := by positivity
        exact_mod_cast this) (by push_cast; exact h.T0)
  have hf' := (sc.PO_le hD fun ω => mul_nonneg (ind_nonneg _) (sub_nonneg.2 (h01 ω).2)).trans
    (mul_le_mul_of_nonneg_left hf (by linarith))
  refine ⟨A, fun r0 f => (Law.pi fun _ => sc.cellLaw pa.k).E fun c => succ (r0, f, c),
    fun r0 f => (Law.pi fun _ => sc.cellLaw pa.k).E fun c =>
      ind (sc.E0 (pa := pa) η (r0, f, c)) * (1 - succ (r0, f, c)),
    fun k => ⟨(hA k).1, (rp_monoN (hA k).2 IN).mono ?_⟩,
    fun _ _ => ⟨Law.E_nonneg _ fun _ => (h01 _).1, Law.E_le _ fun _ => (h01 _).2⟩,
    fun r0 f ms => le_trans ?_ (hw r0 f ms),
    ?_,
    fun r0 f ha => ?_⟩
  · rw [← Nat.cast_le (α := ℝ)]
    push_cast
    have tI : (pa.t : ℝ) ≤ N := le_trans (le_add_of_nonneg_right (by positivity)) IN'
    set z := (p : ℝ) ^ (600 * pa.k + 6) with hz
    have pz : (p : ℝ) ≤ z := le_self_pow₀ h.p1 (by omega)
    have D2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ D1'
    have zz : (N : ℝ) * z ≤ N * z * D ^ 2 := le_mul_of_one_le_right (by positivity) D2
    calc _ ≤ N * z + N * z + N * z * D ^ 2 + N * z := by
          gcongr ?_ * ?_ + ?_ * ?_ + ?_ * ?_ * _ + ?_
          · linarith [h.v1p]
          · exact h.pw (by omega)
          · exact h.pw (by omega)
          · calc _ ≤ (p : ℝ) ^ (600 * pa.k + 1) * p := by gcongr; exact_mod_cast h.qp
              _ ≤ z := by rw [← pow_succ]; exact h.pw (by omega)
              _ ≤ _ := le_mul_of_one_le_left (by positivity) (t1.trans tI)
      _ ≤ N * z * D ^ 2 * 4 := by linarith
      _ ≤ N * z * D ^ 2 * p := by gcongr; linarith [h.p32]
      _ = _ := by rw [hz]; ring
  · rw [mul_div_assoc]; push_cast; gcongr
  · have e := sc.PO_E (pa := pa) fun ω => ind (sc.E0 η ω) * (1 - succ ω)
    refine e.symm.le.trans ?_
    refine (Law.E_mono _ fun ω => ?_).trans ((Law.E_add _ _ _).le.trans ((add_le_add hs hf').trans ?_))
    · have := h01 ω
      by_cases g : sc.GdK (sc.St pa s) s (1 / p ^ (600 * pa.k)) (p ^ (600 * pa.k + 1) * pa.q) ω <;>
        by_cases g' : sc.E0 η ω <;> simp only [ind, g, g', not_true, not_false_iff, and_true,
          and_false, if_true, if_false] <;> linarith [this.1, this.2]
    · have a1 : D * (1 - 1 / (p : ℝ) ^ (600 * pa.k)) ^ p ^ (600 * pa.k + 1) ≤ 1 / p := by
        have b := pow_le_pow_left₀ (sub_nonneg.2 ε1) (Real.one_sub_le_exp_neg (1 / (p : ℝ) ^ (600 * pa.k)))
          (p ^ (600 * pa.k + 1))
        have c : ((p ^ (600 * pa.k + 1) : ℕ) : ℝ) * -(1 / (p : ℝ) ^ (600 * pa.k)) = -p := by
          push_cast; field_simp; ring
        rw [← Real.exp_nat_mul, c] at b
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right b (by linarith)).trans t4
      have a3 : D * (((p ^ (600 * pa.k + 1) : ℕ) : ℝ) * pa.q * (1 / (D * p ^ (600 * pa.k + 3)))) ≤ 1 / p := by
        push_cast
        calc _ ≤ D * ((p : ℝ) ^ (600 * pa.k + 1) * p * (1 / (D * p ^ (600 * pa.k + 3)))) := by
              gcongr; exact_mod_cast h.qp
          _ = _ := by field_simp; ring
      have a4 : D * ((pa.d : ℝ) / (1 / (D * p ^ (600 * pa.k + 3))
          * ((pa.t * p ^ (600 * pa.k + 5) * D ^ 2 : ℕ) : ℝ))) ≤ 1 / p := by
        push_cast
        calc _ ≤ D * ((p : ℝ) * pa.t / (1 / (D * p ^ (600 * pa.k + 3))
                * (pa.t * p ^ (600 * pa.k + 5) * D ^ 2))) := by
              gcongr _ * (?_ / _); exact h.d
          _ = _ := by field_simp; ring
      have a5 : 1 / (p : ℝ) ≤ 1 / r ^ 2 / 6 := by
        have : (32 : ℝ) ^ 3 ≤ r ^ 3 := by gcongr
        rw [hr, div_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg r])
      have a6 : 8 * (1 / r ^ 2) ≤ 1 / (4 * r) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have a7 : 0 ≤ 1 / r ^ 2 := by positivity
      rw [mul_add, mul_add]
      have a8 : 7 / r ^ 2 = 7 * (1 / r ^ 2) := by ring
      linarith
  · have b := mul_le_mul_of_nonneg_left (sc.sc_big hb pa hQ hk r0 f) (show 0 ≤ 2 / η by positivity)
    rw [← Law.E_mul] at b
    refine le_trans (sub_le_sub_right (sub_le_sub_left b 1) _) ?_
    rw [sub_sub, ← Law.E_add, sub_le_iff_le_add, ← Law.E_add]
    refine Law.le_E _ fun c => ?_
    have n0 : 0 ≤ sc.rho.E fun ρ => ind (pa.k < (sc.W (pa := pa) (r0, f, c) ρ).card) :=
      Law.E_nonneg _ fun _ => ind_nonneg _
    by_cases g : sc.E0 (pa := pa) η (r0, f, c)
    · rw [ind_pos g]; have := mul_nonneg (show 0 ≤ 2 / η by positivity) n0; linarith
    · rw [ind_neg g]
      have a : (sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f)) ≤ (sc.rho.E fun ρ => ind (sc.good (pa := pa) (r0, f, c) ρ))
          + sc.rho.E fun ρ => ind (pa.k < (sc.W (pa := pa) (r0, f, c) ρ).card) := by
        rw [← Law.E_add]
        refine Law.E_mono _ fun ρ => ?_
        by_cases u : pa.k < (sc.W (pa := pa) (r0, f, c) ρ).card
        · rw [ind_pos u]; linarith [ind_le_one (sc.Acc r0 f ρ f), ind_nonneg (sc.good (pa := pa) (r0, f, c) ρ)]
        · rw [ind_neg u, add_zero]; exact ind_mono fun H => ⟨H, not_lt.1 u⟩
      have g2 := not_le.1 g
      have : 1 ≤ 2 / η * sc.rho.E fun ρ => ind (pa.k < (sc.W (pa := pa) (r0, f, c) ρ).card) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ η0]; linarith
      linarith [(h01 (r0, f, c)).1]
end Scheme
end PlainSigFloors
