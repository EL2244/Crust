import RedrawFloors.AzumaFloorEvent
import RedrawFloors.EndToEndFloor
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

lemma Early.Calls.monoN : ∀ {t : Early X Y M S} {n n' a : ℕ}, t.Calls n a → n ≤ n' → t.Calls n' a
  | .late _, _, _, _, h, _ => h
  | .query _ _, _, _, _, h, hab => ⟨h.1, fun y => Early.Calls.monoN (h.2 y) hab⟩
  | .sign _ _, _, _, _, h, hab => ⟨h.1.trans hab, fun y => Early.Calls.monoN (h.2 y) (by omega)⟩
  | @Early.coin _ _ _ _ _ _ _ _, _, _, _, h, hab => fun ω => Early.Calls.monoN (h ω) hab

lemma yA_nonneg {η q : ℝ} {v J : ℕ} (h0 : 0 < η) (h1 : η ≤ 1) (hv : 1 ≤ v) (hq : (v : ℝ) ≤ q)
    (hJ : 1 ≤ J) : 0 ≤ yA η q v J := by
  have l2 := log_two_gt_d9
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  refine log_nonneg ?_
  rw [le_div_iff₀ (by positivity)]
  have : (2 / 3 : ℝ) ≤ J * log 2 := by nlinarith
  nlinarith

/-- The constant arithmetic of the explicit bound. -/
lemma explicit_const {η q ys : ℝ} {v : ℕ} (h0 : 0 < η) (h1 : η ≤ 1) (hv : 1 ≤ v) (hq : (v : ℝ) ≤ q)
    (hy : 2 ≤ ys) (hr : log (8.5 * (q / √v) * ys / η) ≤ ys) :
    let J := ⌈ys * √(v / 2) / log 2⌉₊
    1 ≤ J ∧ (2 : ℝ) ^ J ≤ 2 * exp (ys * √(v / 2)) ∧ hA η q v J ≤ ys * √(v / 2) ∧
      4 * RA η q v J ^ 2 ≤ 11.5 * v * J ^ 2 := by
  intro J
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have hl : 0 < log 2 := by linarith
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  set s := √((v : ℝ) / 2) with hs
  have s0 : 0 < s := by positivity
  have s2 : s ^ 2 = v / 2 := sq_sqrt (by positivity)
  have s1 : 0.705 ≤ s := by nlinarith
  have L1 : 1.41 ≤ ys * s := by nlinarith
  have j1 : ys * s ≤ J * log 2 := by
    have := Nat.le_ceil (ys * s / log 2); rwa [div_le_iff₀ hl] at this
  have j2 : J * log 2 ≤ ys * s + log 2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ ys * s / log 2 by positivity)).le
    have := mul_le_mul_of_nonneg_right this hl.le
    rwa [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at this
  have hJ : 1 ≤ J := Nat.ceil_pos.2 (by positivity)
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have y0 := yA_nonneg h0 h1 hv hq hJ
  have q0 : 0 < q := by linarith
  have ys0 : 0 < ys := by linarith
  set κ := J * log 2 / (ys * s) with hκ
  have κ1 : 1 ≤ κ := (one_le_div (by positivity)).2 j1
  have hΛ : J * log 2 = κ * (ys * s) := by rw [hκ]; field_simp
  have w0 : 0 < √(v : ℝ) := by positivity
  have w2 : √(v : ℝ) ^ 2 = v := sq_sqrt (by positivity)
  have w3 : 12 * s ≤ 8.5 * √(v : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity) |> fun h => h
    nlinarith
  have y1 : yA η q v J ≤ ys + log κ := by
    refine le_trans ?_ (add_le_add_left hr _)
    rw [← log_mul (by positivity) (by positivity), yA, hΛ]
    refine log_le_log (by positivity) ?_
    have e : 8.5 * (q / √v) * ys / η * κ = 8.5 * √v * (q * κ * ys) / (η * √(v : ℝ) ^ 2) := by
      field_simp
    rw [e, w2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right w3 (show 0 ≤ q * κ * ys by positivity)
    linarith
  have r1 : 1 ≤ √κ := one_le_sqrt.2 κ1
  have r2 : √κ ^ 2 = κ := sq_sqrt (by linarith)
  have r3 : log κ ≤ 2 * (√κ - 1) := by
    have := log_le_sub_one_of_pos (show 0 < √κ by linarith)
    rw [log_sqrt (by linarith)] at this; linarith
  have y2 : yA η q v J ≤ ys * √κ := by nlinarith
  have y3 : yA η q v J ^ 2 ≤ ys ^ 2 * κ := by
    have := pow_le_pow_left₀ y0 y2 2
    rwa [mul_pow, r2] at this
  have y4 : v * yA η q v J ^ 2 ≤ 2 * (ys * s) * (J * log 2) := by
    have := mul_le_mul_of_nonneg_left y3 (show (0 : ℝ) ≤ v by positivity)
    have e : 2 * (ys * s) * (J * log 2) = 2 * s ^ 2 * (ys ^ 2 * κ) := by rw [hΛ]; ring
    rw [e, s2]; linarith
  have hh : hA η q v J ≤ ys * s := by
    rw [hA, div_le_iff₀ (by positivity)]; linarith
  have hh0 : 0 ≤ hA η q v J := by unfold hA; positivity
  have j3 : J * log 2 ≤ 0.6932 * J := by nlinarith
  refine ⟨hJ, ?_, hh, ?_⟩
  · have := exp_le_exp.2 j2
    rw [exp_add, exp_nat_mul, exp_log (by norm_num)] at this; linarith
  · have J2 : 0 ≤ (J : ℝ) ^ 2 := by positivity
    unfold RA
    rcases max_choice (v * yA η q v J) (hA η q v J + 2) with e | e <;> rw [e]
    · have a1 : (ys * s) * (J * log 2) ≤ (0.6932 * J) * (0.6932 * J) :=
        mul_le_mul (j1.trans j3) j3 (by positivity) (by positivity)
      have a2 : v * yA η q v J ^ 2 ≤ J ^ 2 := by linarith
      have a3 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ v by positivity)
      have a4 : 0 ≤ (v : ℝ) * J ^ 2 := by positivity
      linarith
    · have a1 : hA η q v J + 2 ≤ 1.69 * J := by linarith
      have a2 := pow_le_pow_left₀ (by linarith) a1 2
      have a3 := mul_le_mul_of_nonneg_right hv' J2
      linarith

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

theorem no_rewind_explicit : sc.NoRewindExplicit := by
  intro Q0 qS v q η δ ys t hb hv hQ hq hη hη1 hδ hδ1 hy hr ht hM
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have qS0 : (0 : ℝ) ≤ qS := by positivity
  have hvq : (v : ℝ) ≤ q := by linarith
  obtain ⟨hJ, k1, k2, k3⟩ := explicit_const hη hη1 hv hvq hy hr
  set J := ⌈ys * √(v / 2) / log 2⌉₊
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have E1 : 1 ≤ exp (ys * √(v / 2)) := one_le_exp (by positivity)
  have k4 := exp_le_exp.2 k2
  set E := exp (ys * √(v / 2))
  have l0 : 0 ≤ log (1 / δ) := log_nonneg ((one_le_div hδ).2 hδ1)
  set ℓ := log (1 / δ)
  set i := 1 / η with hi
  have i1 : 1 ≤ i := (one_le_div hη).2 hη1
  have i2 : i ≤ i ^ 2 := by nlinarith
  set t0 := max 1 ⌈11.5 * v * ℓ * i ^ 2⌉₊ with ht0
  have t1 : 1 ≤ t0 := le_max_left _ _
  have t1' : (1 : ℝ) ≤ t0 := by exact_mod_cast t1
  have x0 : 0 ≤ 11.5 * v * ℓ * i ^ 2 := by positivity
  have t2 : 11.5 * v * ℓ * i ^ 2 ≤ t0 :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have t3 : (t0 : ℝ) ≤ 1 + 11.5 * v * ℓ * i ^ 2 := by
    rw [ht0]; push_cast
    exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one x0])
  have he : ∀ x : ℝ, 0 ≤ x → 2 * x / epsA η q v J ≤ 22 * x * (i ^ 2 * E) := fun x hx => by
    have e : 2 * x / epsA η q v J = 22 * x * (i * exp (hA η q v J)) := by
      rw [epsA, exp_neg, hi]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul i2 k4 (by positivity) (by positivity))
      (by positivity)
  have hε : 0 < epsA η q v J := by unfold epsA; positivity
  set B := i ^ 2 * E with hB
  have B1 : E ≤ B := le_mul_of_one_le_left (by linarith) (by linarith)
  have tB : t = 24 * (v ^ 2 + q) * (1 + ℓ) * B := by rw [ht, hB, hi]; field_simp
  have hN : ((t0 * 2 ^ J : ℕ) : ℝ) ≤ 2 * B + 23 * v * ℓ * B := by
    have := mul_le_mul t3 k1 (by positivity) (by positivity)
    push_cast; rw [hB] at *; linarith
  have hK : (⌈2 * ℓ / epsA η q v J⌉₊ : ℝ) ≤ B + 22 * ℓ * B := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / epsA η q v J by positivity)
    have := he ℓ l0
    linarith
  have B0 : 0 ≤ B := by linarith
  have q0 : 0 ≤ q := by linarith
  have n1 : 0 ≤ (v : ℝ) ^ 2 * B := by positivity
  have n2 : 0 ≤ (v : ℝ) ^ 2 * ℓ * B := by positivity
  have n3 : 0 ≤ q * ℓ * B := by positivity
  have n4 : v * B ≤ q * B := mul_le_mul_of_nonneg_right hvq B0
  have n5 : B ≤ v * B := le_mul_of_one_le_left B0 hv'
  have hT : ((t0 * 2 ^ J * v + ⌈2 * ℓ / epsA η q v J⌉₊ * (qS + v) : ℕ) : ℝ) ≤ t := by
    have a1 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ v by positivity)
    have a2 := mul_le_mul hK hq (by positivity) (by positivity)
    rw [tB, Nat.cast_add, Nat.cast_mul _ v, Nat.cast_mul _ (qS + v), Nat.cast_add]
    linarith
  have hN' : ((t0 * 2 ^ J : ℕ) : ℝ) ≤ t :=
    le_trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ hv).trans (Nat.le_add_right _ _))) hT
  have hBt : 22 * B ≤ t := by rw [tB]; linarith
  obtain ⟨A, hA, hw⟩ := sc.no_rewind_floor Q0 qS v J t0 q η δ hb hv (by linarith) hvq hη hη1 hδ hδ1 hJ t1
    (hQ.trans (le_mul_of_one_le_right q0 t1'))
    (by
      refine le_trans ?_ t2
      rw [div_le_iff₀ (by positivity)]
      have e : 11.5 * v * ℓ * i ^ 2 * (J * η) ^ 2 = 11.5 * v * J ^ 2 * ℓ := by rw [hi]; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right k3 l0)
    (by
      refine le_trans ?_ t2
      rw [div_le_iff₀ (by positivity)]
      have e : 11.5 * v * ℓ * i ^ 2 * (J * η) = 11.5 * (v * J * i) * ℓ := by rw [hi]; field_simp
      have : 1 ≤ v * J * i := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hv' hJ') i1
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) l0)
    (by
      refine (he _ (by positivity)).trans (le_trans ?_ hM)
      have := mul_le_mul hN' hBt (by positivity) (by linarith)
      linarith)
  exact ⟨A, _, _, hA, hN', hT, hw⟩

/-- The level form for any admissible t0 and J. -/
lemma no_rewind_level' (Q0 qS v qs J t0 : ℕ) (q lam : ℝ) (hb : sc.Bounds Q0 qS v) (hv : 1 ≤ v)
    (hqS : (qS : ℝ) ≤ q) (hvq : (v : ℝ) ≤ q) (hl : 4 ≤ lam)
    (hM : (2 : ℝ) ^ (2 * lam) ≤ Fintype.card M) (hL : sc.Level lam qs) (hJ : 1 ≤ J) (ht : 1 ≤ t0)
    (hQ : (Q0 : ℝ) ≤ q * t0) (hα : 0 < sc.alpha) (n1 : t0 * 2 ^ J ≤ qs)
    (n2 : ((t0 * 2 ^ J : ℕ) : ℝ) ≤ 0.3 * sc.alpha * 2 ^ lam / (lam * v)) :
    lam * log 2 - log (40 * lam * q / sc.alpha ^ 2) ≤ hA sc.alpha q v J := by
  by_contra hc
  push Not at hc
  have a1 := sc.alpha_le_one
  have hh := (const_h sc.alpha q v J hα a1 hv hvq hJ).2.2.2
  have TA := sc.no_rewind_floor_end_to_end Q0 qS v J t0 q hb hv hqS hvq hJ ht hQ hα
  have k4 : hPrime sc.alpha q v J = hA sc.alpha q v J + log (1 / sc.alpha) := rfl
  set α := sc.alpha
  set h := hPrime α q v J
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have q1 : 1 ≤ q := by linarith
  have lam0 : 0 < lam := by linarith
  set W : ℝ := 2 ^ lam with hW
  have W0 : 0 < W := by positivity
  have eW : exp (lam * log 2) = W := by rw [hW, rpow_def_of_pos (by norm_num), mul_comm]
  set B := α * W / lam with hB
  have B0 : 0 < B := by positivity
  have BW : B ≤ W := by rw [hB, div_le_iff₀ lam0]; nlinarith
  have e1 : 40 * (exp h * q) < B := by
    have := exp_lt_exp.2 (show h < lam * log 2 - log (40 * lam * q / α ^ 2) + log (1 / α) by linarith)
    rw [exp_add, exp_sub, eW, exp_log (by positivity), exp_log (by positivity)] at this
    have e : W / (40 * lam * q / α ^ 2) * (1 / α) = B / (40 * q) := by rw [hB]; field_simp
    rw [e, lt_div_iff₀ (by positivity)] at this; linarith
  have x1 : 1 ≤ exp h := one_le_exp hh
  have x2 : exp (h + 1) ≤ 2.72 * exp h := by
    rw [exp_add]; have := exp_one_lt_d9; nlinarith
  have x3 : exp h ≤ exp h * q := le_mul_of_one_le_right (by linarith) q1
  have x4 : h + 1 ≤ lam := by
    have : exp (h + 1) ≤ exp (lam * log 2) := by rw [eW]; linarith
    have := exp_le_exp.1 this
    have := log_two_lt_d9
    nlinarith
  have n3 : ((t0 * 2 ^ J : ℕ) : ℝ) * v ≤ 0.3 * B := by
    rw [le_div_iff₀ (by positivity)] at n2
    rw [hB, ← mul_div_assoc, le_div_iff₀ lam0]; linarith
  have n4 : ((t0 * 2 ^ J : ℕ) : ℝ) ≤ ((t0 * 2 ^ J : ℕ) : ℝ) * v :=
    le_mul_of_one_le_right (by positivity) hv'
  obtain ⟨A, hA, hw⟩ := TA (by
    refine le_trans ?_ hM
    rw [two_mul lam, rpow_add (by norm_num), ← hW]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) W0.le)
  have hN : 1 ≤ t0 * 2 ^ J * v := Nat.mul_pos (Nat.mul_pos ht (by positivity)) hv
  have lv := hL A _ (hN.trans (Nat.le_add_right _ _)) fun k => (hA k).monoN n1
  have hK : (⌈2 * exp (h + 1)⌉₊ : ℝ) ≤ 6.5 * exp h := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * exp (h + 1) by positivity)
    linarith
  have a2 := mul_le_mul hK (show (qS : ℝ) + v ≤ 2 * q by linarith) (by positivity) (by positivity)
  rw [Nat.cast_add, Nat.cast_mul _ v, Nat.cast_mul _ (qS + v), Nat.cast_add,
    rpow_neg (by norm_num), ← hW, ← div_eq_mul_inv, le_div_iff₀ W0] at lv
  have a3 : 0.63 * α / lam ≤ 0.63 * α / (h + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) x4
  have a4 := mul_le_mul_of_nonneg_right (a3.trans hw) W0.le
  have e : 0.63 * α / lam * W = 0.63 * B := by rw [hB]; ring
  linarith

theorem no_rewind_level : sc.NoRewindLevel := by
  intro Q0 qS v qs J q lam hb hv hqS hvq hl hM hL hJd hJ
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have q0 : 0 < q := by linarith
  have lam0 : 0 < lam := by linarith
  have a0 : 0 ≤ sc.alpha :=
    Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => ind_nonneg _
  set t0 := max 1 ⌈Q0 / q⌉₊
  have t1 : 1 ≤ t0 := le_max_left _ _
  have t1' : (0 : ℝ) < t0 := by exact_mod_cast t1
  set x := min (qs : ℝ) (0.3 * sc.alpha * 2 ^ lam / (lam * v)) with hx
  have x0 : 0 ≤ x / t0 := by positivity
  have j1 : (J : ℝ) ≤ logb 2 (x / t0) := (Nat.le_floor_iff' (by omega)).1 hJd.le
  have x1 : 0 < x / t0 := x0.lt_of_ne fun h => by rw [← h, logb_zero] at j1; linarith
  rw [le_logb_iff_rpow_le (by norm_num) x1, rpow_natCast, le_div_iff₀ t1'] at j1
  have j2 : ((t0 * 2 ^ J : ℕ) : ℝ) ≤ x := by push_cast; linarith
  have hα : 0 < sc.alpha := a0.lt_of_ne fun h => by
    have := min_le_right (qs : ℝ) (0.3 * sc.alpha * 2 ^ lam / (lam * v))
    rw [← hx, ← h] at this
    have h2 : (0 : ℝ) < 2 ^ J * t0 := by positivity
    simp at this; linarith
  have H := sc.no_rewind_level' Q0 qS v qs J t0 q lam hb hv hqS hvq hl hM hL hJ t1
    (by
      have : Q0 / q ≤ t0 := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      rw [div_le_iff₀ q0] at this; linarith)
    hα (by exact_mod_cast j2.trans (min_le_left _ _)) (j2.trans (min_le_right _ _))
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have hl2 : 0 < log 2 := by linarith
  have y0 := yA_nonneg hα sc.alpha_le_one hv hvq hJ
  have y1 : yA sc.alpha q v J ≤ log (8.4 * q * J / (sc.alpha * v)) := by
    refine log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ q * J := by positivity
    nlinarith
  have y2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 y1 2) (show (0 : ℝ) ≤ v by positivity)
  rw [hA, le_div_iff₀ (by positivity)] at H
  rw [logb, logb, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (H.trans y2)
  field_simp
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.no_rewind_floor
#print axioms PlainSigFloors.Scheme.prGood_ge
#print axioms PlainSigFloors.Scheme.no_rewind_explicit
#print axioms PlainSigFloors.Scheme.no_rewind_level
