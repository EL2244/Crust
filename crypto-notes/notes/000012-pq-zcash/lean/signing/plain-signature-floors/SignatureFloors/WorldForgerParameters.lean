-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldScaleBound
import Mathlib.Analysis.Complex.ExponentialBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- All parameters as powers of p. -/
def parP (Q0 qS v q k t p : ℕ) : Par where
  Q0 := Q0
  qS := qS
  v := v
  q := q
  k := k
  t := t
  S := p ^ 7
  np := p ^ 13
  mp := t / p ^ 37
  N := p ^ 13 * (t / p ^ 37) * p ^ 12
  eL := 1 / (((p : ℝ) ^ k) ^ 6 * p ^ 90)
  e2 := 1 / (((p : ℝ) ^ k) ^ 2 * p ^ 81)
  e3 := 1 / (8 * p ^ 43 * (16 * k) ^ k * (((p ^ 13 * (t / p ^ 37) : ℕ) : ℝ) * k + 1) ^ k)
  dl := 1 / p ^ 46
  bb := p ^ 18
  L := ((p : ℝ) ^ k) ^ 5 * p ^ 86
  ee := 1 / p ^ (600 * k)

/-- The facts on a parameter set, in real form. -/
structure Num (pa : Par) (p : ℕ) : Prop where
  p32 : (32 : ℝ) ≤ p
  k1 : (1 : ℝ) ≤ pa.k
  v1 : (1 : ℝ) ≤ pa.v
  kp : 4 * (pa.k : ℝ) ≤ p
  vp : 4 * (pa.v : ℝ) ≤ p
  qp : (pa.q : ℝ) ≤ p
  S : (pa.S : ℝ) = p ^ 7
  np : (pa.np : ℝ) = p ^ 13
  m : (pa.m : ℝ) = p ^ 13 * pa.mp
  N : (pa.N : ℝ) = pa.m * p ^ 12
  mp : (p : ℝ) ≤ pa.mp
  nw : (pa.nw : ℝ) * p ^ 4 ≤ pa.t
  mnw : (pa.m : ℝ) ≤ pa.nw
  d : (pa.d : ℝ) ≤ p * pa.t
  t1 : (pa.t : ℝ) ≤ p ^ 38 * pa.mp
  t2 : (pa.t : ℝ) ≤ p ^ (3 * p)
  eL : pa.eL = 1 / (((p : ℝ) ^ pa.k) ^ 6 * p ^ 90)
  e2 : pa.e2 = 1 / (((p : ℝ) ^ pa.k) ^ 2 * p ^ 81)
  e3 : pa.e3 = 1 / (8 * p ^ 43 * pa.c2 * ((pa.m : ℝ) * pa.k + 1) ^ pa.k)
  dl : pa.dl = 1 / p ^ 46
  bb : pa.bb = p ^ 18
  L : pa.L = ((p : ℝ) ^ pa.k) ^ 5 * p ^ 86
  ee : 1 / p ^ (600 * pa.k) = pa.ee

lemma num_parP {Q0 qS v q k t p : ℕ} (hp : 32 ≤ p) (hk : 1 ≤ k) (hv : 1 ≤ v) (hvq : v ≤ q)
    (hqk : 4 * q * k ≤ p) (hQ : Q0 ≤ t) (h1 : p ^ 38 ≤ t) (h2 : t ≤ p ^ (3 * p)) :
    Num (parP Q0 qS v q k t p) p := by
  have p0 : 0 < p ^ 37 := by positivity
  set mp := t / p ^ 37 with hmp
  have a1 : p ≤ mp := (Nat.le_div_iff_mul_le p0).2 (by rw [← pow_succ']; exact h1)
  have a2 : p ^ 37 * mp ≤ t := Nat.mul_div_le _ _
  have a3 : t ≤ p ^ 38 * mp := by
    have := Nat.lt_mul_div_succ t p0
    rw [← hmp] at this
    have h : mp + 1 ≤ p * mp := by nlinarith
    calc t ≤ p ^ 37 * (mp + 1) := this.le
      _ ≤ p ^ 37 * (p * mp) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have a4 : p ^ 7 * (p ^ 13 * mp + p ^ 13 * mp * p ^ 12) * p ^ 4 ≤ t := by
    have h : 1 + p ^ 12 ≤ p * p ^ 12 := by
      have : 1 ≤ p ^ 12 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    calc _ = p ^ 24 * mp * (1 + p ^ 12) := by ring
      _ ≤ p ^ 24 * mp * (p * p ^ 12) := Nat.mul_le_mul_left _ h
      _ = p ^ 37 * mp := by ring
      _ ≤ t := a2
  have a5 : p ^ 13 * mp ≤ p ^ 7 * (p ^ 13 * mp + p ^ 13 * mp * p ^ 12) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have kp : 4 * k ≤ p := by nlinarith
  have qp : 4 * q ≤ p := by nlinarith
  have a6 : Q0 + q * (t + p ^ 7 * (p ^ 13 * mp + p ^ 13 * mp * p ^ 12)) ≤ p * t := by
    have h : p ^ 7 * (p ^ 13 * mp + p ^ 13 * mp * p ^ 12) ≤ t :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans a4
    generalize p ^ 7 * (p ^ 13 * mp + p ^ 13 * mp * p ^ 12) = z at h
    have h3 := Nat.mul_le_mul_left q h
    have h4 := Nat.mul_le_mul_right t qp
    have h5 : t ≤ q * t := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  constructor
  · exact_mod_cast hp
  · exact_mod_cast hk
  · exact_mod_cast hv
  · exact_mod_cast kp
  · exact_mod_cast (show 4 * v ≤ p by omega)
  · exact_mod_cast (show q ≤ p by omega)
  · exact Nat.cast_pow _ _
  · exact Nat.cast_pow _ _
  · rw [Par.m, Nat.cast_mul]; congr 1; exact Nat.cast_pow _ _
  · rw [← Nat.cast_pow, ← Nat.cast_mul]; rfl
  · exact_mod_cast a1
  · exact_mod_cast a4
  · exact_mod_cast a5
  · exact_mod_cast a6
  · exact_mod_cast a3
  · exact_mod_cast h2
  all_goals rfl

namespace Num
variable {pa : Par} {p : ℕ} (h : Num pa p)
include h

lemma p0 : (0 : ℝ) < p := by linarith [h.p32]
lemma p1 : (1 : ℝ) ≤ p := by linarith [h.p32]
lemma pw {a b : ℕ} (hab : a ≤ b) : (p : ℝ) ^ a ≤ p ^ b := pow_le_pow_right₀ h.p1 hab
lemma u1 : (1 : ℝ) ≤ p ^ pa.k := one_le_pow₀ h.p1
lemma mp1 : (1 : ℝ) ≤ pa.mp := h.p1.trans h.mp
lemma m13 : (p : ℝ) ^ 13 ≤ pa.m := by
  rw [h.m]; exact le_mul_of_one_le_right (by positivity) h.mp1
lemma m0 : (0 : ℝ) < pa.m := lt_of_lt_of_le (pow_pos h.p0 _) h.m13
lemma mpm : (pa.mp : ℝ) ≤ pa.m := by
  rw [h.m]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.p1)
lemma nwt : (pa.nw : ℝ) ≤ pa.t :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.p1)).trans h.nw
lemma k1p : (pa.k : ℝ) + 1 ≤ p := by linarith [h.kp, h.k1]
lemma v1p : (pa.v : ℝ) + 1 ≤ p := by linarith [h.vp, h.v1]
lemma c3 : pa.c3 ^ pa.k ≤ ((p : ℝ) ^ pa.k) ^ 3 := by
  rw [← pow_mul, mul_comm, pow_mul, Par.c3]; gcongr; exact h.k1p
lemma k16 : 16 * (pa.k : ℝ) ≤ p ^ 2 := by nlinarith [h.kp, h.p32]
lemma c2 : pa.c2 ≤ ((p : ℝ) ^ pa.k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul, Par.c2]; gcongr; exact h.k16
lemma c2pos : 0 < pa.c2 := by have := h.k1; unfold Par.c2; positivity
lemma vk : ((pa.v : ℝ) + 1) ^ pa.k ≤ p ^ pa.k := by gcongr; exact h.v1p
lemma log1 : 1 ≤ Real.log p := by
  rw [Real.le_log_iff_exp_le h.p0]; linarith [Real.exp_one_lt_d9, h.p32]

lemma condJ : pa.m * pa.c3 ^ pa.k < pa.e3 * pa.bb ^ (p ^ 2) := by
  have p0 := h.p0
  have c2 := h.c2pos
  have hk : pa.k ≤ p := by exact_mod_cast (show (pa.k : ℝ) ≤ p by linarith [h.k1p])
  have hp : 32 ≤ p := by exact_mod_cast h.p32
  have mt : (pa.m : ℝ) ≤ p ^ (3 * p) := (h.mnw.trans h.nwt).trans h.t2
  have m1 : (1 : ℝ) ≤ pa.m := (one_le_pow₀ h.p1).trans h.m13
  have mk : (pa.m : ℝ) * pa.k + 1 ≤ p ^ (3 * p) * p :=
    le_trans (by nlinarith) (mul_le_mul mt h.k1p (by positivity) (by positivity))
  rw [h.e3, h.bb, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  calc _ ≤ (p : ℝ) ^ (3 * p) * (p ^ pa.k) ^ 3 * (p * p ^ 43 * (p ^ pa.k) ^ 2 * (p ^ (3 * p) * p) ^ pa.k) := by
        have c3 : 0 ≤ pa.c3 := by unfold Par.c3; positivity
        gcongr ?_ * ?_ * (?_ * _ * ?_ * ?_ ^ _)
        · exact h.c3
        · linarith [h.p32]
        · exact h.c2
    _ = (p : ℝ) ^ (3 * p + 6 * pa.k + 44 + 3 * p * pa.k) := by ring
    _ < _ := by
        rw [← pow_mul]
        exact pow_lt_pow_right₀ (by linarith [h.p32]) (by nlinarith)

lemma cond3 : pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ 1 / p ^ 43 / 8 := by
  have p0 := h.p0
  have c2 := h.c2pos
  rw [h.e3]; apply le_of_eq; field_simp
lemma condD : pa.k ^ 2 * pa.dl ≤ 1 / p ^ 43 / 8 := by
  have p0 := h.p0
  rw [h.dl, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (p : ℝ) ^ 2 * (p ^ 43 * p) := by gcongr ?_ ^ 2 * (_ * ?_) <;> linarith [h.k1p, h.p32]
    _ = _ := by ring
lemma cond2 : pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ 1 / p ^ 43 / 4 := by
  have p0 := h.p0
  have c2 := h.c2pos
  rw [h.e2, h.bb]
  calc _ ≤ 1 / (((p : ℝ) ^ pa.k) ^ 2 * p ^ 81) * p * (p ^ pa.k) ^ 2 * (p ^ 18) ^ 2 := by
        gcongr ?_ * ?_ * ?_ * _; exacts [h.k1p, h.c2]
    _ = 1 / p ^ 43 / p := by field_simp
    _ ≤ _ := by gcongr; linarith [h.p32]

lemma meet : (pa.v : ℝ) * pa.nw / (pa.t + 1) ≤ 1 / p ^ 3 := by
  have p0 := h.p0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (p : ℝ) * pa.nw * p ^ 3 := by gcongr ?_ * _ * _; linarith [h.v1p]
    _ = pa.nw * p ^ 4 := by ring
    _ ≤ _ := by linarith [h.nw]

lemma hits : pa.S * (pa.m * (0.92 : ℝ) ^ pa.m + pa.m * (pa.v * pa.m / (pa.t + 1))
      + 1 / p ^ 43 * (2 * pa.v * pa.d))
      + pa.m * (2 * Scheme.b1 pa (p ^ 2) + pa.k + pa.v + pa.S * Scheme.bRare pa + pa.S * Scheme.bHit pa)
      ≤ pa.S * pa.np * (pa.mp * (1 / p) / 12) := by
  have p0 := h.p0
  have m0 := h.m0
  have v2 : 2 * (pa.v : ℝ) ≤ p := by linarith [h.vp, h.v1]
  have t1 : (0.92 : ℝ) ^ pa.m ≤ 1 / p ^ 3 := by
    have := WindowBounds.a_pow (a := 0.08) (by norm_num) (by norm_num) pa.m
    rw [show (1 - 0.08 : ℝ) = 0.92 by norm_num, le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]
    have e : (p : ℝ) ^ 3 * 32 ≤ pa.m :=
      le_trans (by rw [pow_succ (n := 3)]; gcongr; exact h.p32) ((h.pw (show 3 + 1 ≤ 13 by norm_num)).trans h.m13)
    have z : (0 : ℝ) ≤ 0.92 ^ pa.m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e z, mul_nonneg z (pow_pos p0 3).le]
  have t2 : (pa.v : ℝ) * pa.m / (pa.t + 1) ≤ 1 / p ^ 3 :=
    le_trans (by gcongr _ * ?_ / _; exact h.mnw) h.meet
  have t3 : 1 / (p : ℝ) ^ 43 * (2 * pa.v * pa.d) ≤ pa.m * (1 / p ^ 3) := by
    calc _ ≤ 1 / (p : ℝ) ^ 43 * (p * (p * (p ^ 38 * pa.m))) := by
          gcongr _ * (?_ * ?_)
          exact h.d.trans (by gcongr; exact h.t1.trans (by gcongr _ * ?_; exact h.mpm))
      _ = _ := by field_simp
  have t4 : 2 * Scheme.b1 pa (p ^ 2) ≤ 2 * p ^ 4 := by
    rw [Scheme.b1, h.S, h.bb]; push_cast
    have a : (2 * pa.v : ℝ) * (pa.k + 1) * p ^ 2 ≤ p * p * p ^ 2 := by gcongr; exact h.k1p
    have b : ((p : ℝ) ^ 7) ^ 3 * pa.v / p ^ 18 = p ^ 3 * pa.v := by field_simp
    have c := mul_le_mul_of_nonneg_left v2 (pow_pos p0 3).le
    rw [b]; nlinarith
  have t5 : (pa.k : ℝ) + pa.v ≤ p ^ 4 := by
    have := h.pw (show 1 ≤ 4 by norm_num); rw [pow_one] at this; linarith [h.kp, h.vp]
  have t6 : Scheme.bRare pa ≤ 1 / p ^ 3 := by
    rw [Scheme.bRare, h.e2, h.L]
    calc _ ≤ ((p : ℝ) ^ pa.k) ^ 3 * p * p / (1 / ((p ^ pa.k) ^ 2 * p ^ 81) * ((p ^ pa.k) ^ 5 * p ^ 86)) := by
          gcongr ?_ * ?_ * ?_ / _
          exacts [h.c3, h.k1p, by linarith [h.v1p]]
      _ = _ := by field_simp
  have t7 : Scheme.bHit pa ≤ 1 / p ^ 3 + 1 / p ^ 3 := by
    rw [Scheme.bHit, h.eL, h.L, h.N, h.S]
    refine add_le_add ?_ ?_
    · calc _ ≤ (p : ℝ) * ((p ^ pa.k) ^ 5 * p ^ 86) * (1 / ((p ^ pa.k) ^ 6 * p ^ 90)) * p ^ pa.k := by
            gcongr ?_ * _ * _ * ?_
            exacts [by linarith [h.p32], h.vk]
        _ = _ := by field_simp
    · calc _ ≤ (p : ℝ) * p ^ 7 * pa.m * p / (pa.m * p ^ 12) := by
            gcongr ?_ * _ * _ * ?_ / _
            exacts [by linarith [h.kp, h.k1], h.v1p]
        _ = _ := by field_simp
  calc _ ≤ pa.S * (pa.m * (1 / p ^ 3) + pa.m * (1 / p ^ 3) + pa.m * (1 / p ^ 3))
        + pa.m * (3 * (p : ℝ) ^ 4 + pa.S * (1 / p ^ 3) + pa.S * (1 / p ^ 3 + 1 / p ^ 3)) := by
        gcongr _ * (_ * ?_ + _ * ?_ + ?_) + _ * (?_ + _ * ?_ + _ * ?_)
        linarith
    _ = pa.m * p ^ 4 * 9 := by rw [h.S]; field_simp; ring
    _ ≤ pa.m * p ^ 4 * (p ^ 2 / 12) := by gcongr; nlinarith [h.p32]
    _ = _ := by rw [h.S, h.np, h.m]; field_simp

lemma cost {γ : ℝ} (hγ : 1 / p ≤ γ) : 1 / (p : ℝ) ^ 40 * pa.d + 1
    + pa.mp * γ / 3 * pa.k * (Real.log (1 / (1 / p ^ 40)) + 2 + 2 * Real.log pa.S
      + Real.log (pa.S * pa.np * pa.k / pa.dl))
    + pa.mp * pa.S * pa.k ^ 2 / (pa.np + 1) * Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2)
    ≤ 44 * (pa.mp * γ * (pa.k * Real.log p)) := by
  have p0 := h.p0
  have l1 := h.log1
  have k1 := h.k1
  have mp1 := h.mp1
  have kp : (pa.k : ℝ) ≤ p := by linarith [h.k1p]
  have g0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have w : pa.mp * (1 / p) ≤ pa.mp * γ * (pa.k * Real.log p) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by nlinarith))
  have a1 : 1 / (p : ℝ) ^ 40 * pa.d ≤ pa.mp * (1 / p) := by
    calc _ ≤ 1 / (p : ℝ) ^ 40 * (p * (p ^ 38 * pa.mp)) := by
          gcongr; exact h.d.trans (by gcongr; exact h.t1)
      _ = _ := by field_simp
  have a2 : (1 : ℝ) ≤ pa.mp * (1 / p) := by rw [mul_one_div, one_le_div p0]; exact h.mp
  have a3 : Real.log (1 / (1 / (p : ℝ) ^ 40)) + 2 + 2 * Real.log pa.S
      + Real.log (pa.S * pa.np * pa.k / pa.dl) ≤ 123 * Real.log p := by
    have : Real.log (pa.S * pa.np * pa.k / pa.dl) ≤ Real.log ((p : ℝ) ^ 67) := by
      rw [h.S, h.np, h.dl]
      refine Real.log_le_log (by positivity) ?_
      calc _ ≤ (p : ℝ) ^ 7 * p ^ 13 * p / (1 / p ^ 46) := by gcongr
        _ = _ := by field_simp
    rw [Real.log_pow] at this
    rw [one_div_one_div, show Real.log pa.S = 7 * Real.log p by rw [h.S, Real.log_pow]; norm_num,
      Real.log_pow]
    push_cast at *; linarith
  have a4 : Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2) ≤ p ^ 3 := by
    have mt : (pa.mp : ℝ) ≤ p ^ (3 * p) := h.mpm.trans ((h.mnw.trans h.nwt).trans h.t2)
    have mk : (pa.k : ℝ) * pa.mp + 1 ≤ p ^ (3 * p) * p :=
      le_trans (by nlinarith) (mul_le_mul mt h.k1p (by positivity) (by positivity))
    have : Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2) ≤ Real.log ((p : ℝ) ^ (6 * p + 9)) := by
      rw [h.S]
      refine Real.log_le_log (by positivity) ?_
      calc _ ≤ (p : ℝ) ^ 7 * (p ^ (3 * p) * p) ^ 2 := by gcongr
        _ = _ := by ring
    rw [Real.log_pow] at this
    have lp := Real.log_le_sub_one_of_pos p0
    refine this.trans ?_
    push_cast
    calc _ ≤ (p : ℝ) ^ 2 * p := by gcongr <;> nlinarith [h.p32]
      _ = _ := by ring
  have a5 : pa.mp * pa.S * pa.k ^ 2 / (pa.np + 1) * Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2)
      ≤ pa.mp * (1 / p) := by
    refine (mul_le_mul_of_nonneg_left a4 (by positivity)).trans ?_
    rw [h.S, h.np]
    calc _ ≤ pa.mp * (p : ℝ) ^ 7 * p ^ 2 / p ^ 13 * p ^ 3 := by gcongr; linarith
      _ = _ := by field_simp
  have a6 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ pa.mp * γ / 3 * pa.k by positivity)
  linarith

lemma T0 : pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1
    ≤ (pa.t + pa.nw) * (p : ℝ) ^ (8 * pa.k + 100) := by
  have p0 := h.p0
  have u1 := h.u1
  set u := (p : ℝ) ^ pa.k with hu
  set I : ℝ := pa.t + pa.nw
  have vp : (pa.v : ℝ) ≤ p := by linarith [h.v1p]
  have big : ∀ a b : ℕ, (p : ℝ) ≤ u ^ a * p ^ (b + 1) := fun a b =>
    (le_self_pow₀ h.p1 (by omega)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ u1))
  have s1 : pa.sz1 ≤ u ^ 7 * p ^ 99 := by
    rw [Par.sz1, h.eL, h.S]
    have two : (2 : ℝ) ^ pa.k ≤ u := by rw [hu]; gcongr; linarith [h.p32]
    calc _ ≤ u ^ 7 * p ^ 98 + p ^ 7 * u * p / (1 / (u ^ 6 * p ^ 90)) := by
          gcongr ?_ + _ * ?_ * ?_ / _
          exact le_trans (by linarith [h.k1p]) (big 7 97)
      _ = u ^ 7 * p ^ 98 * 2 := by field_simp; ring
      _ ≤ u ^ 7 * p ^ 98 * p := by gcongr; linarith [h.p32]
      _ = _ := by ring
  have s0 : 0 ≤ pa.sz1 := by rw [Par.sz1, h.eL]; positivity
  have s2 : ((pa.v : ℝ) + 1) ^ pa.k * pa.sz1 ≤ u ^ 8 * p ^ 99 :=
    (mul_le_mul h.vk s1 s0 (by positivity)).trans_eq (by ring)
  have s3 : pa.v / pa.eL ≤ u ^ 8 * p ^ 99 := by
    rw [h.eL]
    calc _ ≤ p / (1 / (u ^ 6 * p ^ 90)) := by gcongr
      _ = u ^ 6 * p ^ 91 := by field_simp
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ u1 (by norm_num)) (h.pw (by norm_num))
          (by positivity) (by positivity)
  have tI : (pa.t : ℝ) ≤ I := le_add_of_nonneg_right (by positivity)
  have nI : (pa.S : ℝ) * (pa.m + pa.N) ≤ I := by
    have : (pa.nw : ℝ) = pa.S * (pa.m + pa.N) := by rw [Par.nw]; push_cast; ring
    rw [← this]; exact le_add_of_nonneg_left (by positivity)
  have mI : (pa.S : ℝ) * pa.m ≤ I := le_trans (by gcongr; exact le_add_of_nonneg_right (by positivity)) nI
  have I0 : 0 ≤ I := by positivity
  have e0 : 0 ≤ pa.v / pa.eL := by rw [h.eL]; positivity
  calc _ = pa.t * pa.v + pa.S * (pa.m + pa.N) * ((pa.v + 1) ^ pa.k * pa.sz1)
        + pa.S * pa.m * (pa.v / pa.eL) + I * ((pa.v + 1) ^ pa.k * pa.sz1) := by rw [Par.sz0]; ring
    _ ≤ I * (u ^ 8 * p ^ 99) + I * (u ^ 8 * p ^ 99) + I * (u ^ 8 * p ^ 99) + I * (u ^ 8 * p ^ 99) := by
        gcongr ?_ * ?_ + ?_ * ?_ + ?_ * ?_ + _ * ?_
        exact vp.trans (big 8 98)
    _ = I * (u ^ 8 * p ^ 99) * 4 := by ring
    _ ≤ I * (u ^ 8 * p ^ 99) * p := by gcongr; linarith [h.p32]
    _ = _ := by rw [hu]; ring
end Num
end PlainSigFloors
