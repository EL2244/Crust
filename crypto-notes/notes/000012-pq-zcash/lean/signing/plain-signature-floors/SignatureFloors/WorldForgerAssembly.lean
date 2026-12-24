-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldWeightedStageCore
import SignatureFloors.BinomialFloorStatement
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- t drawn from s with weight 1/t -/
def harmonicLaw (s : Finset ℕ) (h : 0 < ∑ t ∈ s, 1 / (t : ℝ)) : Law s where
  p t := 1 / ((t : ℕ) : ℝ) / ∑ t ∈ s, 1 / (t : ℝ)
  nonneg _ := by positivity
  sum_one := by rw [← sum_div, sum_coe_sort s fun t => 1 / (t : ℝ), div_self h.ne']

lemma harmonicLaw_E (s : Finset ℕ) (h) (g : ℕ → ℝ) : ((harmonicLaw s h).E fun t => g t)
    = (∑ t ∈ s, 1 / (t : ℝ) * g t) / ∑ t ∈ s, 1 / (t : ℝ) := by
  rw [← sum_coe_sort s fun t => 1 / (t : ℝ) * g t, sum_div]
  exact sum_congr rfl fun t _ => by simp only [harmonicLaw]; ring

def w_cond {W : Type} [Fintype W] (μ : Law W) (G : W → Prop) (h : 0 < μ.E fun w => ind (G w)) : Law W where
  p w := μ.p w * ind (G w) / μ.E fun w => ind (G w)
  nonneg w := div_nonneg (mul_nonneg (μ.nonneg w) (ind_nonneg _)) h.le
  sum_one := by rw [← sum_div]; exact div_self h.ne'

lemma w_cond_E {W : Type} [Fintype W] (μ : Law W) (G : W → Prop) (h) (g : W → ℝ) :
    (w_cond μ G h).E g * (μ.E fun w => ind (G w)) = μ.E fun w => ind (G w) * g w := by
  rw [Law.E, sum_mul]
  exact sum_congr rfl fun w _ => by simp only [w_cond]; field_simp

lemma w_peel {W : Type} {A : Type 1} [Fintype W] (μ : Law W) (a0 : A) (bad : A → W → Prop) (G : W → Prop)
    {e : ℝ} (H : ∀ G1 : W → Prop, (∀ w, G1 w → G w) → e < (μ.E fun w => ind (G1 w)) →
      ∃ a, (μ.E fun w => ind (G1 w ∧ bad a w)) ≤ 4 / 5 * μ.E fun w => ind (G1 w)) :
    ∀ j : ℕ, ∃ as : ℕ → A, (μ.E fun w => ind (G w ∧ ∀ i < j, bad (as i) w)) ≤ max e ((4 / 5) ^ j)
  | 0 => ⟨fun _ => a0, le_max_of_le_right (by simpa using μ.E_le fun _ => ind_le_one _)⟩
  | j + 1 => by
      obtain ⟨as, h⟩ := w_peel μ a0 bad G H j
      by_cases c : e < μ.E fun w => ind (G w ∧ ∀ i < j, bad (as i) w)
      · obtain ⟨a, ha⟩ := H _ (fun w h => h.1) c
        have h' := (le_max_iff.1 h).resolve_left (not_le.2 c)
        refine ⟨fun i => if i < j then as i else a, le_max_of_le_right (le_trans (μ.E_mono fun w =>
          ind_mono fun K => ⟨⟨K.1, fun i hi => ?_⟩, ?_⟩) (ha.trans (by rw [pow_succ]; linarith)))⟩
        · simpa [hi] using K.2 i (by omega)
        · simpa using K.2 j (by omega)
      · exact ⟨as, le_max_of_le_left (le_trans (μ.E_mono fun w => ind_mono fun K =>
          ⟨K.1, fun i hi => K.2 i (by omega)⟩) (not_lt.1 c))⟩

lemma w_pick {W I : Type} [Fintype W] [Fintype I] (μ : Law W) (G : W → Prop) (h) (LI : Law I)
    (pw err b : I → W → ℝ) (h1 : ∀ i w, pw i w ≤ 1) (h2 : ∀ i, (w_cond μ G h).E (err i) ≤ 1 / 10)
    (h3 : ∀ w, (LI.E fun i => b i w) ≤ 1 / 2) (h4 : ∀ i w, G w → 1 - b i w - err i w ≤ pw i w) :
    ∃ i, (μ.E fun w => ind (G w ∧ pw i w < 1 / 4)) ≤ 4 / 5 * μ.E fun w => ind (G w) := by
  have := CellLearner.law_nonempty LI
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => μ.E fun w => ind (G w) * b i w
  have a := LI.le_E hi
  rw [Law.E_comm] at a
  have a2 := a.trans (μ.E_mono (h := fun w => ind (G w) * (1 / 2)) fun w => by
    rw [Law.E_mul]; exact mul_le_mul_of_nonneg_left (h3 w) (ind_nonneg _))
  have a3 := mul_le_mul_of_nonneg_right (h2 i) h.le
  rw [w_cond_E] at a3
  have a4 := μ.E_mono (g := fun w => 3 / 4 * ind (G w ∧ pw i w < 1 / 4))
    (h := fun w => ind (G w) * b i w + ind (G w) * err i w) fun w => by
      by_cases g : G w
      · have := h4 i w g
        have := h1 i w
        rw [ind_pos g]
        by_cases u : pw i w < 1 / 4
        · rw [ind_pos ⟨g, u⟩]; linarith
        · rw [ind_neg fun K => u K.2]; linarith
      · rw [ind_neg g, ind_neg fun K => g K.1]; simp
  rw [Law.E_mul, Law.E_add] at a4
  rw [Law.E_mul'] at a2
  exact ⟨i, by linarith⟩

lemma w_P {Q0 q v : ℕ} {η δ Λ : ℝ} (hv : 1 ≤ v) (hq : v ≤ q) (η0 : 0 < η) (η1 : η ≤ 1 / 2)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 2) (hΛ : 1 ≤ Λ) :
    8 ≤ kP q v η Λ ∧ (4 * q * kP q v η Λ : ℕ) ≤ 2 * P0 Q0 q v η δ Λ ∧
      Λ + Real.log (1 + Q0) ≤ P0 Q0 q v η δ Λ ∧ 1 ≤ η * P0 Q0 q v η δ Λ ∧
      16 * (1 + Real.log (1 / δ)) ≤ P0 Q0 q v η δ Λ ∧ 0 ≤ Real.log (1 / δ) := by
  have hk : 4 / η * (v * Real.log (1 + q / v) / Λ + 1) ≤ kP q v η Λ := Nat.le_ceil _
  have l0 : 0 ≤ Real.log (1 + q / v) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have l1 : 0 ≤ Real.log (1 + Q0) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have l2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div δ0]; linarith)
  have k8 : (8 : ℝ) ≤ kP q v η Λ := by
    refine le_trans ?_ hk
    have a : (8 : ℝ) ≤ 4 / η := by rw [le_div_iff₀ η0]; linarith
    have b : 0 ≤ v * Real.log (1 + q / v) / Λ := by positivity
    nlinarith
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hv.trans hq
  have qk : (8 : ℝ) ≤ q * kP q v η Λ := by nlinarith
  have e : 2 * (q * kP q v η Λ * (Λ + Real.log (1 + Q0) + Real.log (1 / δ))) ≤ P0 Q0 q v η δ Λ := by
    have : 0 ≤ q * kP q v η Λ * (Λ + Real.log (1 + Q0) + Real.log (1 / δ)) := by positivity
    rw [P0, le_div_iff₀ η0]; nlinarith
  refine ⟨by exact_mod_cast k8, by push_cast; nlinarith, by nlinarith, ?_, by nlinarith, l2⟩
  rw [P0, mul_div_cancel₀ _ η0.ne']; nlinarith

lemma w_num {δ r p : ℝ} (δ0 : 0 < δ) (l0 : 0 ≤ Real.log (1 / δ))
    (hr : 32 * (1 + Real.log (1 / δ)) ≤ r) (rp : 1000 * r ≤ p) :
    Real.exp (-(r / 5)) ≤ δ / 4 ∧ Real.exp (-p) * (3 / δ) ≤ 1 / p := by
  have e : Real.exp (-Real.log (1 / δ)) = δ := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log δ0]
  have a : Real.exp (-(r / 5)) ≤ δ / 4 := by
    calc _ ≤ Real.exp (-Real.log (1 / δ) + -4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by
        rw [Real.exp_add, e, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (exp_neg_le_inv (by norm_num)) δ0.le
  refine ⟨a, ?_⟩
  have p0 : 0 < p := by linarith
  have b : Real.exp (-p) ≤ δ / 4 * (1 / (3 / 4 * p)) := by
    calc _ ≤ Real.exp (-(r / 5) + -(3 / 4 * p)) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul a (exp_neg_le_inv (by positivity)) (Real.exp_pos _).le (by positivity)
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by field_simp)

set_option maxHeartbeats 1600000 in
theorem forger_bound_small_msg : ForgerBoundSmallMsg := by
  refine ⟨14000, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc Q0 qS v q η δ Λ hb hv hq η0 η1 δ0 δ1 hΛ hM
  obtain ⟨k8, f1, f2, f3, f5, f6⟩ := w_P (Q0 := Q0) hv (show v ≤ q by omega) η0 η1 δ0 δ1 hΛ
  have havg := sc.sc_avg hb hv hq η0 (show 0 < Λ by linarith)
  generalize P0 Q0 q v η δ Λ = P at *
  generalize kP q v η Λ = k at *
  have Pp : 2 * P ≤ (⌈2 * P⌉₊ : ℕ) := Nat.le_ceil _
  have q1 : 1 ≤ q := by omega
  have n32 : 32 ≤ 4 * q * k := by nlinarith
  have P16 : 16 ≤ P := by linarith
  have pP : ((⌈2 * P⌉₊ : ℕ) : ℝ) ≤ P ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * P by linarith); nlinarith
  generalize ⌈2 * P⌉₊ = r at Pp pP
  have hqk : 4 * q * k ≤ r := by exact_mod_cast f1.trans Pp
  have hr : 32 ≤ r := n32.trans hqk
  have r32 : (32 : ℝ) ≤ r := by linarith
  have kr : 4 * k ≤ r := le_trans (by nlinarith) hqk
  have qr : q ≤ r := le_trans (by nlinarith) hqk
  have r4 : 32 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr _
  have rp : 1000 * r ≤ r ^ 5 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (by omega)
  have hη : 1 / (r : ℝ) ≤ η := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨p, hp⟩ : ∃ p, p = r ^ 5 := ⟨_, rfl⟩
  rw [← hp] at rp
  have hp' : (p : ℝ) = r ^ 5 := by exact_mod_cast hp
  have rp' : 1000 * (r : ℝ) ≤ p := by exact_mod_cast rp
  have p1 : (1 : ℝ) ≤ p := by linarith
  have pw : ∀ a b : ℕ, 10 * a ≤ b → (p : ℝ) ^ a ≤ P ^ b := fun a b hab =>
    calc (p : ℝ) ^ a ≤ ((P ^ 2) ^ 5) ^ a := by rw [hp']; gcongr
      _ = P ^ (10 * a) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hab
  have pp1 : p ^ 38 ≤ p ^ (700 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have pp0 : 1 ≤ p ^ (700 * k) := Nat.one_le_pow _ _ (by omega)
  have t0a : p ^ (700 * k) ≤ (1 + Q0) * p ^ (700 * k) := Nat.le_mul_of_pos_left _ (by omega)
  have t0b : 1 + Q0 ≤ (1 + Q0) * p ^ (700 * k) := Nat.le_mul_of_pos_right _ pp0
  have hZ := Scheme.sc_Z (t0 := (1 + Q0) * p ^ (700 * k)) (by omega) (show 0 ≤ Λ by linarith)
  set B := (1 + (Q0 : ℝ)) * Real.exp Λ with hB
  have B1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (Real.one_le_exp (by linarith))
  have tB : ((⌈(((1 + Q0) * p ^ (700 * k) : ℕ) : ℝ) * Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ 2 * (B * p ^ (700 * k)) := by
    have b := Nat.ceil_lt_add_one
      (show 0 ≤ (((1 + Q0) * p ^ (700 * k) : ℕ) : ℝ) * Real.exp Λ by positivity)
    have c : (((1 + Q0) * p ^ (700 * k) : ℕ) : ℝ) * Real.exp Λ = B * p ^ (700 * k) := by push_cast; ring
    have d : 1 ≤ B * p ^ (700 * k) := one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ p1)
    linarith
  generalize ⌈(((1 + Q0) * p ^ (700 * k) : ℕ) : ℝ) * Real.exp Λ⌉₊ = t1 at hZ tB
  generalize (1 + Q0) * p ^ (700 * k) = t0 at hZ t0a t0b
  have Bp : B ≤ (p : ℝ) ^ p := by
    calc B = Real.exp (Λ + Real.log (1 + Q0)) := by
          rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]
      _ ≤ Real.exp (p * 1) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 ^ p := Real.exp_nat_mul _ _
      _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
  have t2 : t1 ≤ p ^ (3 * p) := by
    have : (t1 : ℝ) ≤ p ^ (3 * p) :=
      calc (t1 : ℝ) ≤ p * (p ^ p * p ^ (700 * k)) := tB.trans (by gcongr; linarith)
        _ = p ^ (p + 700 * k + 1) := by ring
        _ ≤ _ := pow_le_pow_right₀ p1 (by omega)
    exact_mod_cast this
  obtain ⟨n1, n2⟩ := w_num (r := r) (p := p) δ0 f6 (by linarith) rp'
  have D2 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℕ) := Nat.le_ceil _
  have D3 : ((⌈2 / δ⌉₊ : ℕ) : ℝ) ≤ 3 / δ := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ 2 / δ by positivity)
    have b : 1 ≤ 1 / δ := by rw [one_le_div δ0]; linarith
    have c : 3 / δ = 2 / δ + 1 / δ := by ring
    linarith
  have D1 : 1 ≤ ⌈2 / δ⌉₊ := Nat.ceil_pos.2 (by positivity)
  generalize ⌈2 / δ⌉₊ = D at D1 D2 D3
  have Z0 : 0 < ∑ t ∈ Icc t0 t1, 1 / (t : ℝ) := by linarith
  let Ok : (PK → Early X Y M S) × (R0 → (X → Y) → ℝ) → Prop := fun a =>
    (∀ z, (a.1 z).Plain ∧ (a.1 z).Calls (2 * t1 + 1) ((2 * t1 + 1) * p ^ (600 * k + 7) * D ^ 2)) ∧
    (∀ r0 f, 0 ≤ a.2 r0 f ∧ a.2 r0 f ≤ 1) ∧
    ∀ r0 f (ms : List M), a.2 r0 f - (ms.length + (2 * t1 + 1 : ℕ)) * (p ^ (600 * k + 1) / Fintype.card M)
      ≤ sc.winEarly (sc.sk r0 f) (sc.pk r0 f) f (a.1 (sc.pk r0 f)) ms
  obtain ⟨as, has⟩ := w_peel (A := Subtype Ok) sc.WU
    ⟨(fun _ => .late .giveup, fun _ _ => 0), fun _ => ⟨trivial, trivial⟩, fun _ _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ => sub_nonpos.2 (by positivity)⟩
    (fun a w => a.1.2 w.1 w.2 < 1 / 4) (fun w => η ≤ sc.rho.E fun ρ => ind (sc.Acc w.1 w.2 ρ w.2))
    (e := δ / 2) (fun G1 g1 g2 => by
      have g0 : 0 < sc.WU.E fun w => ind (G1 w) := by linarith
      letI : Tilt R0 X Y := ⟨w_cond sc.WU G1 g0⟩
      have core := fun t : Icc t0 t1 => by
        have ht0 := (mem_Icc.1 t.2).1
        have ht1 := (mem_Icc.1 t.2).2
        have hn := num_parP (Q0 := Q0) (qS := qS) (v := v) (q := q) (k := k) (t := t) (p := p)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (ht1.trans t2)
        exact sc.stage_core hn r32 hp' hη (by linarith) (by
            refine le_of_mul_le_mul_left (le_trans ?_ hn.t1) (by positivity)
            rw [← pow_add]
            have : ((p ^ (700 * k) : ℕ) : ℝ) ≤ (t : ℕ) := Nat.cast_le.2 (t0a.trans ht0)
            rw [Nat.cast_pow] at this
            exact (pow_le_pow_right₀ p1 (show 38 + (600 * k + 4) ≤ 700 * k by omega)).trans this)
          (N := 2 * t1 + 1) D1 (fun w => by
            show sc.WU.p w * ind (G1 w) / _ ≤ _
            rw [mul_div_assoc, mul_comm]
            refine mul_le_mul_of_nonneg_right (le_trans ?_ D2) (Law.nonneg _ _)
            rw [div_le_div_iff₀ g0 δ0]
            nlinarith [ind_le_one (G1 w)])
          ((mul_le_mul_of_nonneg_left D3 (Real.exp_pos _).le).trans n2) (sc.fin_hyp hn hb hq)
          (show Q0 ≤ (t : ℕ) by omega) (show 2 * (t : ℕ) ≤ _ by omega)
      choose A pw' err c1 c2 c3 c5 c6 using core
      obtain ⟨i, hi⟩ := w_pick sc.WU G1 g0 (harmonicLaw _ Z0) (fun t w => pw' t w.1 w.2)
        (fun t w => err t w.1 w.2) (fun t w => 2 / η * (sc.sce t w.1 w.2 / k)) (fun i w => (c2 i _ _).2)
        (fun i => (c5 i).trans (one_div_le_one_div_of_le (by norm_num) (by linarith)))
        (fun w => by
          rw [Law.E_mul, harmonicLaw_E _ _ fun t => sc.sce t w.1 w.2 / k]
          calc _ ≤ 2 / η * (η / 4) :=
                mul_le_mul_of_nonneg_left ((div_le_iff₀ Z0).2 (havg _ hZ _ _)) (by positivity)
            _ = _ := by field_simp; norm_num) fun i w g => c6 i _ _ (g1 w g)
      exact ⟨⟨(A i, pw' i), c1 i, c2 i, c3 i⟩, hi⟩) r
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨F, hF, hw⟩ := sc.rep (Fin r) (Law.unif _) (fun i => (as i).1.1) (fun i => (as i).1.2) Q0 qS v
    (2 * t1 + 1) ((2 * t1 + 1) * p ^ (600 * k + 7) * D ^ 2) p (p ^ (600 * k + 1) / Fintype.card M) hb
    (by positivity) (fun i => (as i).2.1) (fun i => (as i).2.2.1) fun i => (as i).2.2.2
  have has' := has.trans (max_le (le_refl (δ / 2)) (by
    have b := pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg (1 / 5)) r
    rw [← Real.exp_nat_mul, show (r : ℝ) * -(1 / 5) = -(r / 5) by ring,
      show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at b
    linarith))
  have mix : sc.prGoodWorld η - δ / 2 - δ / 4 ≤ sc.EW fun r0 f =>
      1 - (1 - (Law.unif (Fin r)).E fun i => (as i).1.2 r0 f) ^ p := by
    rw [Scheme.WU, Law.E_prod] at has'
    refine le_trans (b := sc.EW fun r0 f => ind (η ≤ sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f))
      - ind ((η ≤ sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f)) ∧ ∀ i < r, (as i).1.2 r0 f < 1 / 4) - δ / 4) ?_
      (Law.E_mono _ fun r0 => Law.E_mono _ fun f => ?_)
    · simp only [Scheme.EW, Scheme.prGoodWorld, Law.E_sub, Law.E_const] at has' ⊢
      linarith
    · have u0 := (Law.unif (Fin r)).E_nonneg fun i => ((as i).2.2.1 r0 f).1
      have u1 := (Law.unif (Fin r)).E_le fun i => ((as i).2.2.1 r0 f).2
      have q1 := pow_le_one₀ (n := p) (sub_nonneg.2 u1) (by linarith)
      beta_reduce
      by_cases u : ∀ i < r, (as i).1.2 r0 f < 1 / 4
      · simp only [eq_true u, and_true]; linarith
      · rw [ind_neg (p := _ ∧ _) fun K => u K.2]
        push Not at u
        obtain ⟨i, hi, u⟩ := u
        have a : 1 / (r : ℝ) * (1 / 4) ≤ (Law.unif (Fin r)).E fun i => (as i).1.2 r0 f := by
          refine le_trans ?_ (single_le_sum (f := fun j : Fin r => (Law.unif (Fin r)).p j * (as j).1.2 r0 f)
            (fun j _ => mul_nonneg (Law.nonneg _ _) ((as j).2.2.1 r0 f).1) (mem_univ ⟨i, hi⟩))
          simp only [Law.unif, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left u (by positivity)
        have b := pow_le_pow_left₀ (sub_nonneg.2 u1) ((sub_le_sub_left a 1).trans
          (Real.one_sub_le_exp_neg _)) p
        rw [← Real.exp_nat_mul] at b
        have c : Real.exp (p * -(1 / (r : ℝ) * (1 / 4))) ≤ Real.exp (-(r / 5)) := by
          refine Real.exp_le_exp.2 ?_
          have : (r : ℝ) ≤ r ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
          rw [hp', show (r : ℝ) ^ 5 * -(1 / r * (1 / 4)) = -(r ^ 4 / 4) by field_simp]
          linarith
        linarith [ind_le_one (η ≤ sc.rho.E fun ρ => ind (sc.Acc r0 f ρ f))]
  have hw' := (sub_le_sub_right mix _).trans hw
  clear has has' mix hw as Ok
  have NB : ((2 * t1 + 1 : ℕ) : ℝ) ≤ B * p ^ (700 * k + 1) := by
    have d : 1 ≤ B * p ^ (700 * k) := one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ p1)
    have := mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ p by linarith) (zero_le_one.trans d)
    push_cast; rw [pow_succ, ← mul_assoc]; linarith
  have N1 : 1 ≤ 2 * t1 + 1 := by omega
  generalize 2 * t1 + 1 = N at *
  have DD1 : N * p ^ (600 * k + 7) ≤ N * p ^ (600 * k + 7) * D ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos D1)
  have vz : v ≤ N * p ^ (600 * k + 7) := le_trans (le_trans (by omega)
    (Nat.le_self_pow (n := 600 * k + 7) (by omega) p)) (Nat.le_mul_of_pos_left _ N1)
  have Nz : N ≤ N * p ^ (600 * k + 7) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  refine ⟨_, F, ?_, fun a => ⟨(hF a).1, rp_monoN (hF a).2 (Nat.mul_le_mul_left _ (by omega))⟩,
    le_trans ?_ hw'⟩
  · have a : p * (N * p ^ (600 * k + 7) * D ^ 2 + v) ≤ p * (p * (N * p ^ (600 * k + 7) * D ^ 2)) :=
      Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.mul_le_mul_right _ (show 2 ≤ p by omega)))
    refine (Nat.cast_le.2 a).trans ?_
    have d : (D : ℝ) ≤ p / δ := D3.trans (by gcongr; linarith)
    push_cast
    calc _ ≤ (p : ℝ) * (p * (B * p ^ (700 * k + 1) * p ^ (600 * k + 7) * (p / δ) ^ 2)) := by gcongr
      _ = B * p ^ (1300 * k + 12) / δ ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by linarith)) (by positivity)
  · have c0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
    have a1 : (p : ℝ) * (p * N) * (p ^ (600 * k + 1) / Fintype.card M) ≤ δ / 4 := by
      rw [div_le_iff₀ (by positivity)] at hM
      rw [← mul_div_assoc, div_le_div_iff₀ c0 (by norm_num)]
      refine le_trans ?_ (hM.trans (by nlinarith [mul_pos c0 δ0]))
      calc _ ≤ (p : ℝ) * (p * (B * p ^ (700 * k + 1))) * p ^ (600 * k + 1) * p := by
            gcongr _ * (_ * ?_) * _ * ?_; linarith
        _ = B * p ^ (1300 * k + 5) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pw _ _ (by omega)) (by linarith)
    linarith
end PlainSigFloors
#print axioms PlainSigFloors.forger_bound_small_msg
