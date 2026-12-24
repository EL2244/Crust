-- Part of the proof of the query bounds (definitions in ExperimentDefs).
import SignatureFloors.ForgerParameters
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} {p : ℕ}

lemma fin_hyp (h : Num pa p) (hb : sc.Bounds pa.Q0 pa.qS pa.v) (hq : pa.qS + pa.v ≤ pa.q) :
    sc.Hyp pa := by
  have p0 := h.p0
  have c2 := h.c2pos
  have m0 := h.m0
  refine ⟨hb, hq, by exact_mod_cast h.v1, by exact_mod_cast h.k1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [h.bb]; exact one_le_pow₀ h.p1
  · rw [h.L]; positivity

/-- Some stage has Pr[Gd] ≥ gam / 12 at eps = p^(-600 k). -/
lemma fin_gd (h : Num pa p) (hγ : 1 / p ≤ sc.gam pa) (h5 : sc.HitSumLe pa) (h6 : sc.LCodeScaled pa)
    (h7 : sc.LCode pa) : ∃ s : Fin pa.S, sc.gam pa / 12 ≤
      (sc.PO pa).E fun ω => ind (sc.Gd (sc.St pa s) s (1 / p ^ (600 * pa.k)) ω) := by
  have p0 := h.p0
  have l1 := h.log1
  have k1 := h.k1
  have mp1 := h.mp1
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
  obtain ⟨cd, hcd⟩ := h6 s c (1 / p ^ 40) (by positivity)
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
  have H7 := h7 s c _ (600 * w) cd hcd g0 (by linarith)
  have e : Real.exp (-(600 * w)) = 1 / p ^ (600 * pa.k) := by
    rw [Real.exp_neg, one_div, show 600 * w = (600 * pa.k : ℕ) * Real.log p by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log p0]
  rw [e, ← hγd] at H7
  have hc : sc.cost pa (1 / p ^ 40) ≤ 44 * (pa.mp * γ * w) := h.cost hγ
  have m1 : pa.mp * ((pa.v : ℝ) * pa.nw / (pa.t + 1)) ≤ pa.mp * (γ / 12) := by
    refine mul_le_mul_of_nonneg_left (h.meet.trans ?_) (by positivity)
    calc _ = 1 / (p : ℝ) / p ^ 2 := by field_simp
      _ ≤ _ := by gcongr; nlinarith [h.p32]
  have m2 := mul_le_mul_of_nonneg_left hγ (show (0 : ℝ) ≤ pa.mp by positivity)
  have m3 : pa.mp * γ / 6 * (598 * w) ≤ (pa.mp * γ / 3 - pa.mp * (pa.v * pa.nw / (pa.t + 1))
      - ∑ i, sc.Hit (sc.St pa s) s (c, i)) * (600 * w + Real.log (γ / 2)) := by
    have : 0 ≤ pa.mp * γ := by positivity
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have m4 : pa.mp * γ ≤ pa.mp * γ * w := le_mul_of_one_le_right (by positivity) (by linarith)
  have m5 : 0 ≤ pa.mp * γ := by positivity
  refine ⟨s, le_of_mul_le_mul_left (a := pa.mp * (600 * w)) (le_trans ?_ H7)
    (mul_pos (by linarith) (by linarith))⟩
  linarith

end Scheme
end

/-- The facts on P and p = ceil P. -/
lemma fin_P {Q0 q v : ℕ} {η δ Λ : ℝ} (hv : 1 ≤ v) (hq : v ≤ q) (η0 : 0 < η) (η1 : η ≤ 1 / 2)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 2) (hΛ : 1 ≤ Λ) :
    8 ≤ kP q v η Λ ∧ (4 * q * kP q v η Λ : ℕ) ≤ PP Q0 q v η δ Λ ∧
      Λ + Real.log (1 + Q0) ≤ PP Q0 q v η δ Λ ∧ 2 ≤ η * δ * PP Q0 q v η δ Λ := by
  have hk : 4 / η * (v * Real.log (1 + q / v) / Λ + 1) ≤ kP q v η Λ := Nat.le_ceil _
  have l0 : 0 ≤ Real.log (1 + q / v) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have l1 : 0 ≤ Real.log (1 + Q0) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have k8 : (8 : ℝ) ≤ kP q v η Λ := by
    refine le_trans ?_ hk
    have a : (8 : ℝ) ≤ 4 / η := by rw [le_div_iff₀ η0]; linarith
    have b : 0 ≤ v * Real.log (1 + q / v) / Λ := by positivity
    nlinarith
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hv.trans hq
  have e0 : 0 < η * δ := by positivity
  have e1 : η * δ ≤ 1 / 4 := by nlinarith
  have qk : (8 : ℝ) ≤ q * kP q v η Λ := by nlinarith
  refine ⟨by exact_mod_cast k8, ?_, ?_, ?_⟩
  · rw [PP, le_div_iff₀ e0]; push_cast; nlinarith
  · rw [PP, le_div_iff₀ e0]; nlinarith
  · rw [PP, mul_div_cancel₀ _ e0.ne']; nlinarith

end PlainSigFloors
