-- Part of the proof of the length bounds (definitions in ExperimentDefinitions).
import SignatureFloors.LengthSchedule
import Mathlib.Analysis.Complex.ExponentialBounds
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

/-- All parameters as powers of p. -/
def parL (Q0 qS v q k0 t u g p : ℕ) (ad : Prop) (ha : ℝ) : Par where
  ad := ad
  ha := ha
  Q0 := Q0
  qS := qS
  v := v
  q := q
  k := 2 * k0
  k0 := k0
  u := u
  t := t
  S := p ^ 10
  np := p ^ 17
  mp := t / p ^ 51
  N := p ^ 17 * (t / p ^ 51) * p ^ 17
  θ := 1 / ((g * t * p ^ (120 * k0 + 59) : ℕ) : ℝ)
  el := 1 / ((g : ℝ) * p ^ 2) ^ k0
  eL := 1 / (((g * t * p ^ (120 * k0 + 59) : ℕ) : ℝ) * ((p : ℝ) ^ (2 * k0)) ^ 19 * p ^ 69)
  e2 := 1 / (((g * t * p ^ (120 * k0 + 59) : ℕ) : ℝ) * ((p : ℝ) ^ (2 * k0)) ^ 10 * p ^ 56)
  e3 := 1 / (8 * ((g * t * p ^ (120 * k0 + 59) : ℕ) : ℝ) * (16 * (2 * k0 : ℕ)) ^ (2 * k0)
    * (((p ^ 17 * (t / p ^ 51) : ℕ) : ℝ) * (2 * k0 : ℕ) + 1) ^ (2 * k0))
  dl := 1 / p ^ 62
  bb := ((p : ℝ) ^ (2 * k0)) ^ 4 * p ^ 27
  L := ((g * t * p ^ (120 * k0 + 59) : ℕ) : ℝ) * ((p : ℝ) ^ (2 * k0)) ^ 18 * p ^ 63

/-- The facts on a parameter set, in real form. -/
structure Num (pa : Par) (p Θ : ℕ) : Prop where
  p32 : (32 : ℝ) ≤ p
  k1 : (1 : ℝ) ≤ pa.k
  v1 : (1 : ℝ) ≤ pa.v
  kp : 4 * (pa.k : ℝ) ≤ p
  vp : 4 * (pa.v : ℝ) ≤ p
  qp : (pa.q : ℝ) ≤ p
  S : (pa.S : ℝ) = p ^ 10
  np : (pa.np : ℝ) = p ^ 17
  m : (pa.m : ℝ) = p ^ 17 * pa.mp
  N : (pa.N : ℝ) = pa.m * p ^ 17
  mp : (p : ℝ) ≤ pa.mp
  nw : (pa.nw : ℝ) * p ^ 6 ≤ pa.t
  mnw : (pa.m : ℝ) ≤ pa.nw
  d : (pa.d : ℝ) ≤ p * pa.t
  t1 : (pa.t : ℝ) ≤ p ^ 52 * pa.mp
  t2 : (pa.t : ℝ) ≤ p ^ (3 * p)
  Θ1 : (p : ℝ) ^ 59 ≤ Θ
  Θ2 : (Θ : ℝ) ≤ p ^ (21 * p)
  el : 0 < pa.el
  ha0 : 0 ≤ pa.ha
  ha1 : 2 * pa.ha * p ^ 23 ≤ pa.t
  bTok : (pa.v * (pa.t + pa.u)) ^ pa.k0 / pa.el * ((16 * pa.c3) ^ (12 * pa.k) * pa.θ) ^ pa.k0 ≤ 1 / p ^ 3
  k0 : pa.k = 2 * pa.k0
  θ : pa.θ = 1 / Θ
  eL : pa.eL = 1 / (Θ * ((p : ℝ) ^ pa.k) ^ 19 * p ^ 69)
  e2 : pa.e2 = 1 / (Θ * ((p : ℝ) ^ pa.k) ^ 10 * p ^ 56)
  e3 : pa.e3 = 1 / (8 * Θ * pa.c2 * ((pa.m : ℝ) * pa.k + 1) ^ pa.k)
  dl : pa.dl = 1 / p ^ 62
  bb : pa.bb = ((p : ℝ) ^ pa.k) ^ 4 * p ^ 27
  L : pa.L = Θ * ((p : ℝ) ^ pa.k) ^ 18 * p ^ 63

lemma ln_bTok {v k0 t u g p : ℕ} (hp : 32 ≤ p) (hk : 1 ≤ k0) (kp : 2 * k0 + 1 ≤ p) (vp : v + 1 ≤ p)
    (ht : 1 ≤ t) (hg : 1 ≤ g) (hu : t + u ≤ p * t) :
    ((v : ℝ) * (t + u)) ^ k0 / (1 / ((g : ℝ) * p ^ 2) ^ k0) *
      ((16 * ((((2 * k0 : ℕ) : ℝ) + 1) * (v + 1)) ^ 2) ^ (12 * (2 * k0))
        * (1 / ((g * t * p ^ (120 * k0 + 59) : ℕ) : ℝ))) ^ k0 ≤ 1 / p ^ 3 := by
  have p32 : (32 : ℝ) ≤ p := by exact_mod_cast hp
  have kp' : ((2 * k0 : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast kp
  have vp' : (v : ℝ) + 1 ≤ p := by exact_mod_cast vp
  have hu' : (t : ℝ) + u ≤ p * t := by exact_mod_cast hu
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  have g0 : (0 : ℝ) < g := by exact_mod_cast hg
  rw [div_div_eq_mul_div, div_one, ← mul_pow, ← mul_pow]
  have one : 1 / (p : ℝ) ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  refine (pow_le_pow_left₀ (by positivity) (b := 1 / (p : ℝ) ^ 3) ?_ k0).trans
    (pow_le_of_le_one (by positivity) one (by omega))
  calc _ ≤ (p : ℝ) * (p * t) * (g * p ^ 2) * ((p * (p * p) ^ 2) ^ (12 * (2 * k0))
        * (1 / ((g * t * p ^ (120 * k0 + 59) : ℕ) : ℝ))) := by
        gcongr ?_ * ?_ * _ * ((?_ * (?_ * ?_) ^ 2) ^ _ * _) <;> linarith
    _ = 1 / p ^ 55 := by push_cast; field_simp; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))

lemma num_parL {Q0 qS v q k0 t u g p : ℕ} (hp : 32 ≤ p) (hk0 : 1 ≤ k0) (hv : 1 ≤ v) (hvq : v ≤ q)
    (hqk : 4 * q * (2 * k0) ≤ p) (hQ : Q0 ≤ t) (h1 : p ^ 52 ≤ t) (h2 : t ≤ p ^ (3 * p))
    (hg : 1 ≤ g) (hg2 : g ≤ p ^ p) (hu : t + u ≤ p * t) {ad : Prop} {ha : ℝ} (ha0 : 0 ≤ ha)
    (ha1 : 2 * ha * p ^ 23 ≤ t) : Num (parL Q0 qS v q k0 t u g p ad ha) p (g * t * p ^ (120 * k0 + 59)) := by
  have hk : 1 ≤ 2 * k0 := by omega
  have t1 : 1 ≤ t := (Nat.one_le_pow _ _ (by omega)).trans h1
  have p0 : 0 < p ^ 51 := by positivity
  set mp := t / p ^ 51 with hmp
  have a1 : p ≤ mp := (Nat.le_div_iff_mul_le p0).2 (by rw [← pow_succ']; exact h1)
  have a2 : p ^ 51 * mp ≤ t := Nat.mul_div_le _ _
  have a3 : t ≤ p ^ 52 * mp := by
    have := Nat.lt_mul_div_succ t p0
    rw [← hmp] at this
    have h : mp + 1 ≤ p * mp := by nlinarith
    calc t ≤ p ^ 51 * (mp + 1) := this.le
      _ ≤ p ^ 51 * (p * mp) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have a4 : p ^ 10 * (p ^ 17 * mp + p ^ 17 * mp * p ^ 17) * p ^ 6 ≤ t := by
    have h : 1 + p ^ 17 ≤ p * p ^ 17 := by
      have : 1 ≤ p ^ 17 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    calc _ = p ^ 33 * mp * (1 + p ^ 17) := by ring
      _ ≤ p ^ 33 * mp * (p * p ^ 17) := Nat.mul_le_mul_left _ h
      _ = p ^ 51 * mp := by ring
      _ ≤ t := a2
  have a5 : p ^ 17 * mp ≤ p ^ 10 * (p ^ 17 * mp + p ^ 17 * mp * p ^ 17) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have kp : 4 * (2 * k0) ≤ p := by nlinarith
  have qp : 4 * q ≤ p := by nlinarith
  have a6 : Q0 + q * (t + p ^ 10 * (p ^ 17 * mp + p ^ 17 * mp * p ^ 17)) ≤ p * t := by
    have h : p ^ 10 * (p ^ 17 * mp + p ^ 17 * mp * p ^ 17) ≤ t :=
      (Nat.le_mul_of_pos_right _ (by positivity)).trans a4
    generalize p ^ 10 * (p ^ 17 * mp + p ^ 17 * mp * p ^ 17) = z at h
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
  · have : p ^ 59 ≤ g * t * p ^ (120 * k0 + 59) := (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
    exact_mod_cast this
  · have : g * t * p ^ (120 * k0 + 59) ≤ p ^ (21 * p) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hg2 h2)).trans (by
        rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast this
  · have : 0 < p := by omega
    show 0 < 1 / ((g : ℝ) * p ^ 2) ^ k0
    positivity
  · exact ha0
  · exact ha1
  · exact ln_bTok hp hk0 (show 2 * k0 + 1 ≤ p by omega) (show v + 1 ≤ p by omega) t1 hg hu
  all_goals rfl

namespace Num
variable {pa : Par} {p Θ : ℕ} (h : Num pa p Θ)
include h

lemma p0 : (0 : ℝ) < p := by linarith [h.p32]
lemma p1 : (1 : ℝ) ≤ p := by linarith [h.p32]
lemma pw {a b : ℕ} (hab : a ≤ b) : (p : ℝ) ^ a ≤ p ^ b := pow_le_pow_right₀ h.p1 hab
lemma u1 : (1 : ℝ) ≤ p ^ pa.k := one_le_pow₀ h.p1
lemma mp1 : (1 : ℝ) ≤ pa.mp := h.p1.trans h.mp
lemma Θ0 : (1 : ℝ) ≤ Θ := (one_le_pow₀ h.p1).trans h.Θ1
lemma m13 : (p : ℝ) ^ 17 ≤ pa.m := by
  rw [h.m]; exact le_mul_of_one_le_right (by positivity) h.mp1
lemma m0 : (0 : ℝ) < pa.m := lt_of_lt_of_le (pow_pos h.p0 _) h.m13
lemma mpm : (pa.mp : ℝ) ≤ pa.m := by
  rw [h.m]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.p1)
lemma nwt : (pa.nw : ℝ) ≤ pa.t :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.p1)).trans h.nw
lemma k1p : (pa.k : ℝ) + 1 ≤ p := by linarith [h.kp, h.k1]
lemma v1p : (pa.v : ℝ) + 1 ≤ p := by linarith [h.vp, h.v1]
lemma c3 : pa.c3 ^ pa.k ≤ ((p : ℝ) ^ pa.k) ^ 4 := by
  rw [← pow_mul, mul_comm, pow_mul, Par.c3, show (p : ℝ) ^ 4 = (p * p) ^ 2 by ring]
  gcongr; exacts [h.k1p, h.v1p]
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
  have hk4 : 4 * pa.k ≤ p := by exact_mod_cast h.kp
  have Θ0 := h.Θ0
  rw [h.e3, h.bb, one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  calc _ ≤ (p : ℝ) ^ (3 * p) * (p ^ pa.k) ^ 4 * (p * p ^ (21 * p) * (p ^ pa.k) ^ 2 * (p ^ (3 * p) * p) ^ pa.k) := by
        have c3 : 0 ≤ pa.c3 := by unfold Par.c3; positivity
        gcongr ?_ * ?_ * (?_ * ?_ * ?_ * ?_ ^ _)
        · exact h.c3
        · linarith [h.p32]
        · exact h.Θ2
        · exact h.c2
    _ = (p : ℝ) ^ (24 * p + 7 * pa.k + 1 + 3 * p * pa.k) := by ring
    _ < ((p : ℝ) ^ 27) ^ (p ^ 2) := by
        rw [← pow_mul]
        exact pow_lt_pow_right₀ (by linarith [h.p32]) (by nlinarith)
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.u1)) _

lemma θth : pa.θ ≤ 1 / p ^ 59 := by
  rw [h.θ]; exact one_div_le_one_div_of_le (pow_pos h.p0 _) h.Θ1
lemma θ0 : 0 < pa.θ := by have := h.Θ0; rw [h.θ]; positivity
lemma cond3 : pa.e3 * pa.c2 * (pa.m * pa.k + 1) ^ pa.k ≤ pa.θ / 8 := by
  have p0 := h.p0
  have c2 := h.c2pos
  have Θ0 := h.Θ0
  rw [h.e3, h.θ]; apply le_of_eq; field_simp
lemma condD : pa.k ^ 2 * pa.dl ≤ 1 / p ^ 59 / 8 := by
  have p0 := h.p0
  rw [h.dl, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (p : ℝ) ^ 2 * (p ^ 59 * p) := by gcongr ?_ ^ 2 * (_ * ?_) <;> linarith [h.k1p, h.p32]
    _ = _ := by ring
lemma cond2 : pa.e2 * (pa.k + 1) * pa.c2 * pa.bb ^ 2 ≤ pa.θ / 8 := by
  have p0 := h.p0
  have c2 := h.c2pos
  have Θ0 := h.Θ0
  rw [h.e2, h.bb, h.θ]
  calc _ ≤ 1 / (Θ * ((p : ℝ) ^ pa.k) ^ 10 * p ^ 56) * p * (p ^ pa.k) ^ 2 * ((p ^ pa.k) ^ 4 * p ^ 27) ^ 2 := by
        gcongr ?_ * ?_ * ?_ * _; exacts [h.k1p, h.c2]
    _ = 1 / Θ / p := by field_simp
    _ ≤ _ := by gcongr; linarith [h.p32]

lemma meet5 : (pa.v : ℝ) * pa.nw / (pa.t + 1) ≤ 1 / p ^ 5 := by
  have p0 := h.p0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (p : ℝ) * pa.nw * p ^ 5 := by gcongr ?_ * _ * _; linarith [h.v1p]
    _ = pa.nw * p ^ 6 := by ring
    _ ≤ _ := by linarith [h.nw]
lemma meet : (pa.v : ℝ) * pa.nw / (pa.t + 1) ≤ 1 / p ^ 3 :=
  h.meet5.trans (one_div_le_one_div_of_le (pow_pos h.p0 _) (h.pw (by norm_num)))

lemma hits : (pa.S * (pa.m * (0.92 : ℝ) ^ pa.m + pa.m * (pa.v * pa.m / (pa.t + 1))
      + 1 / p ^ 59 * (2 * pa.v * pa.d))
      + pa.m * (2 * Scheme.b1 pa (p ^ 2) + 2 * pa.k + pa.v + pa.S * Scheme.bRare pa + pa.S * Scheme.bHit pa))
      + pa.m * (pa.S * ((0.992 : ℝ) ^ pa.m + pa.v * pa.m / (pa.t + 1) + Scheme.bRare pa + Scheme.bHit pa)
        + 32 * Scheme.b1 pa (p ^ 2) + pa.v)
      ≤ (p ^ 9 : ℕ) * (pa.m * (14 / p ^ 4)) := by
  have p0 := h.p0
  have m0 := h.m0
  have Θ0 := h.Θ0
  have v2 : 2 * (pa.v : ℝ) ≤ p := by linarith [h.vp, h.v1]
  have t0 : (0.992 : ℝ) ^ pa.m ≤ 1 / p ^ 5 := by
    have := a_pow_le (a := 0.008) (by norm_num) (by norm_num) pa.m
    rw [show (1 - 0.008 : ℝ) = 0.992 by norm_num, le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]
    have e : (p : ℝ) ^ 5 * 32 ^ 2 ≤ pa.m :=
      le_trans (by rw [pow_add (m := 5)]; gcongr; exact h.p32) ((h.pw (show 5 + 2 ≤ 17 by norm_num)).trans h.m13)
    have z : (0 : ℝ) ≤ 0.992 ^ pa.m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e z, mul_nonneg z (pow_pos p0 5).le]
  have t1 : (0.92 : ℝ) ^ pa.m ≤ 1 / p ^ 5 := le_trans (by gcongr; norm_num) t0
  have t2 : (pa.v : ℝ) * pa.m / (pa.t + 1) ≤ 1 / p ^ 5 :=
    le_trans (by gcongr _ * ?_ / _; exact h.mnw) h.meet5
  have t3 : 1 / (p : ℝ) ^ 59 * (2 * pa.v * pa.d) ≤ pa.m * (1 / p ^ 5) := by
    calc _ ≤ 1 / (p : ℝ) ^ 59 * (p * (p * (p ^ 52 * pa.m))) := by
          gcongr _ * (?_ * ?_)
          exact h.d.trans (by gcongr; exact h.t1.trans (by gcongr _ * ?_; exact h.mpm))
      _ = _ := by field_simp
  have t4 : Scheme.b1 pa (p ^ 2) ≤ p ^ 4 / 2 := by
    rw [Scheme.b1, h.S, h.bb]; push_cast
    calc _ ≤ (p : ℝ) / 4 * p * p ^ 2 + (p ^ 10) ^ 3 * (p / 4) * (p ^ pa.k) ^ 4 / ((p ^ pa.k) ^ 4 * p ^ 27) := by
          have c3 : 0 ≤ pa.c3 := by unfold Par.c3; positivity
          gcongr ?_ * ?_ * _ + _ * ?_ * ?_ / _
          exacts [by linarith [h.vp], by linarith [h.kp, h.k1], by linarith [h.vp], h.c3]
      _ = _ := by field_simp; ring
  have t5 : 2 * (pa.k : ℝ) + pa.v ≤ p ^ 4 := by
    have := h.pw (show 1 ≤ 4 by norm_num); rw [pow_one] at this; linarith [h.kp, h.vp]
  have t6 : Scheme.bRare pa ≤ 1 / p ^ 5 := by
    rw [Scheme.bRare, h.e2, h.L, mul_comm 2, pow_mul]
    calc _ ≤ (((p : ℝ) ^ pa.k) ^ 4) ^ 2 * p * p / (1 / (Θ * (p ^ pa.k) ^ 10 * p ^ 56) * (Θ * (p ^ pa.k) ^ 18 * p ^ 63)) := by
          have c3 : 0 ≤ pa.c3 := by unfold Par.c3; positivity
          gcongr ?_ ^ 2 * ?_ * ?_ / _
          exacts [h.c3, h.k1p, by linarith [h.v1p]]
      _ = _ := by field_simp
  have t7 : Scheme.bHit pa ≤ 1 / p ^ 5 + (1 / p ^ 5 + 1 / p ^ 5) := by
    rw [Scheme.bHit, mul_add 2, add_div, ← mul_assoc 2 _ (_ + 1), ← mul_assoc 2 _ (pa.m : ℝ),
      ← mul_assoc 2 _ (pa.S : ℝ), h.eL, h.L, h.N, h.S]
    refine add_le_add ?_ (add_le_add ?_ ?_)
    · calc _ ≤ (p : ℝ) * (Θ * (p ^ pa.k) ^ 18 * p ^ 63) * (1 / (Θ * (p ^ pa.k) ^ 19 * p ^ 69)) * p ^ pa.k := by
            gcongr ?_ * _ * _ * ?_
            exacts [by linarith [h.p32], h.vk]
        _ = _ := by field_simp
    · calc _ ≤ (p : ℝ) * p ^ 10 * pa.m * p / (pa.m * p ^ 17) := by
            gcongr ?_ * _ * _ * ?_ / _
            exacts [by linarith [h.kp, h.vp], h.v1p]
        _ = _ := by field_simp
    · rw [div_le_div_iff₀ (by positivity) (by positivity), h.m]
      refine le_of_mul_le_mul_right (a := (p : ℝ) ^ 18) ?_ (by positivity)
      linarith [h.ha1, h.t1]
  calc _ ≤ (pa.S * (pa.m * (1 / p ^ 5) + pa.m * (1 / p ^ 5) + pa.m * (1 / p ^ 5))
        + pa.m * (2 * (p : ℝ) ^ 4 + pa.S * (1 / p ^ 5) + pa.S * (1 / p ^ 5 + (1 / p ^ 5 + 1 / p ^ 5))))
        + pa.m * (pa.S * (1 / p ^ 5 + 1 / p ^ 5 + 1 / p ^ 5 + (1 / p ^ 5 + (1 / p ^ 5 + 1 / p ^ 5)))
          + 32 * (p ^ 4 / 2) + p ^ 4) := by
        gcongr (_ * (_ * ?_ + _ * ?_ + ?_) + _ * (?_ + _ * ?_ + _ * ?_))
          + _ * (_ * (?_ + ?_ + ?_ + ?_) + _ * ?_ + ?_) <;> linarith [h.k1]
    _ = pa.m * p ^ 4 * (13 * p + 19) := by rw [h.S]; field_simp; ring
    _ ≤ pa.m * p ^ 4 * (14 * p) := by gcongr; linarith [h.p32]
    _ = _ := by push_cast; field_simp

lemma cA : 3 * (1 / (p : ℝ) ^ 54) * pa.d + 1 ≤ 4 * (pa.mp * (1 / p)) := by
  have p0 := h.p0
  have a1 : 1 / (p : ℝ) ^ 54 * pa.d ≤ pa.mp * (1 / p) := by
    calc _ ≤ 1 / (p : ℝ) ^ 54 * (p * (p ^ 52 * pa.mp)) := by
          gcongr; exact h.d.trans (by gcongr; exact h.t1)
      _ = _ := by field_simp
  have a2 : (1 : ℝ) ≤ pa.mp * (1 / p) := by rw [mul_one_div, one_le_div p0]; exact h.mp
  linarith

lemma cK : 0 ≤ Scheme.kap pa (1 / p ^ 54) ∧ Scheme.kap pa (1 / p ^ 54) ≤ 198 * (pa.k * Real.log p) := by
  have p0 := h.p0
  have l1 := h.log1
  have k1 := h.k1
  have kp : (pa.k : ℝ) ≤ p := by linarith [h.k1p]
  have o := fun n : ℕ => (one_le_pow₀ h.p1 : (1 : ℝ) ≤ p ^ n)
  rw [Scheme.kap, h.S, h.np, h.dl, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one, Real.log_pow]
  have a1 : Real.log ((p : ℝ) ^ 10 * p ^ 17 * pa.k * p ^ 62) ≤ Real.log ((p : ℝ) ^ 90) :=
    Real.log_le_log (by positivity) (le_trans (b := (p : ℝ) ^ 10 * p ^ 17 * p * p ^ 62) (by gcongr)
      (le_of_eq (by ring)))
  have a2 : Real.log (4 * (p : ℝ) ^ 10 * p ^ 17 * pa.k ^ 4 * p ^ 54) ≤ Real.log ((p : ℝ) ^ 86) :=
    Real.log_le_log (by positivity) (le_trans (b := p * (p : ℝ) ^ 10 * p ^ 17 * p ^ 4 * p ^ 54)
      (by gcongr; linarith [h.p32]) (le_of_eq (by ring)))
  have b1 : 0 ≤ Real.log ((p : ℝ) ^ 10 * p ^ 17 * pa.k * p ^ 62) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (o _) (o _)) k1) (o _))
  have b2 : 0 ≤ Real.log (4 * (p : ℝ) ^ 10 * p ^ 17 * pa.k ^ 4 * p ^ 54) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (o _)) (o _)) (one_le_pow₀ k1)) (o _))
  rw [Real.log_pow] at a1 a2
  push_cast at *
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  rw [mul_left_comm 198]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

lemma cB : Scheme.bx pa ≤ pa.mp * (1 / p) := by
  have p0 := h.p0
  have l1 := h.log1
  have k1 := h.k1
  have mp1 := h.mp1
  have kp : (pa.k : ℝ) ≤ p := by linarith [h.k1p]
  have a4 : Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2) ≤ p ^ 3 := by
    have mt : (pa.mp : ℝ) ≤ p ^ (3 * p) := h.mpm.trans ((h.mnw.trans h.nwt).trans h.t2)
    have mk : (pa.k : ℝ) * pa.mp + 1 ≤ p ^ (3 * p) * p :=
      le_trans (by nlinarith) (mul_le_mul mt h.k1p (by positivity) (by positivity))
    have : Real.log (pa.S * (pa.k * pa.mp + 1) ^ 2) ≤ Real.log ((p : ℝ) ^ (6 * p + 12)) := by
      rw [h.S]
      refine Real.log_le_log (by positivity) ?_
      calc _ ≤ (p : ℝ) ^ 10 * (p ^ (3 * p) * p) ^ 2 := by gcongr
        _ = _ := by ring
    rw [Real.log_pow] at this
    have lp := Real.log_le_sub_one_of_pos p0
    refine this.trans ?_
    push_cast
    calc _ ≤ (p : ℝ) ^ 2 * p := by gcongr <;> nlinarith [h.p32]
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left a4 (by positivity)).trans ?_
  rw [h.S, h.np]
  calc _ ≤ pa.mp * (p : ℝ) ^ 10 * p ^ 2 * p / p ^ 17 * p ^ 3 := by
        gcongr; exacts [h.v1p, by linarith]
    _ = _ := by field_simp

lemma T0 : pa.sz0 + (pa.t + pa.nw) * (pa.v + 1) ^ pa.k * pa.sz1
    ≤ (pa.t + pa.nw) * (Θ * (p : ℝ) ^ (21 * pa.k + 82)) := by
  have p0 := h.p0
  have u1 := h.u1
  have Θ0 := h.Θ0
  set u := (p : ℝ) ^ pa.k with hu
  set I : ℝ := pa.t + pa.nw
  have vp : (pa.v : ℝ) ≤ p := by linarith [h.v1p]
  have big : ∀ a b : ℕ, (p : ℝ) ≤ Θ * u ^ a * p ^ (b + 1) := fun a b =>
    (le_self_pow₀ h.p1 (by omega)).trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le Θ0 (one_le_pow₀ u1)))
  have s1 : pa.sz1 ≤ Θ * u ^ 20 * p ^ 81 := by
    rw [Par.sz1, h.eL, h.S]
    have two : (2 : ℝ) ^ pa.k ≤ u := by rw [hu]; gcongr; linarith [h.p32]
    calc _ ≤ Θ * u ^ 20 * p ^ 80 + p ^ 10 * u * p / (1 / (Θ * u ^ 19 * p ^ 69)) := by
          gcongr ?_ + _ * ?_ * ?_ / _
          exact le_trans (by linarith [h.k1p]) (big 20 79)
      _ = Θ * u ^ 20 * p ^ 80 * 2 := by field_simp; ring
      _ ≤ Θ * u ^ 20 * p ^ 80 * p := by gcongr; linarith [h.p32]
      _ = _ := by ring
  have s0 : 0 ≤ pa.sz1 := by rw [Par.sz1, h.eL]; positivity
  have s2 : ((pa.v : ℝ) + 1) ^ pa.k * pa.sz1 ≤ Θ * u ^ 21 * p ^ 81 :=
    (mul_le_mul h.vk s1 s0 (by positivity)).trans_eq (by ring)
  have s3 : pa.v / pa.eL ≤ Θ * u ^ 21 * p ^ 81 := by
    rw [h.eL]
    calc _ ≤ p / (1 / (Θ * u ^ 19 * p ^ 69)) := by gcongr
      _ = Θ * u ^ 19 * p ^ 70 := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u1 (by norm_num)) (by positivity))
          (h.pw (by norm_num)) (by positivity) (by positivity)
  have tI : (pa.t : ℝ) ≤ I := le_add_of_nonneg_right (by positivity)
  have nI : (pa.S : ℝ) * (pa.m + pa.N) ≤ I := by
    have : (pa.nw : ℝ) = pa.S * (pa.m + pa.N) := by rw [Par.nw]; push_cast; ring
    rw [← this]; exact le_add_of_nonneg_left (by positivity)
  have mI : (pa.S : ℝ) * pa.m ≤ I := le_trans (by gcongr; exact le_add_of_nonneg_right (by positivity)) nI
  have I0 : 0 ≤ I := by positivity
  have e0 : 0 ≤ pa.v / pa.eL := by rw [h.eL]; positivity
  set z := Θ * u ^ 21 * (p : ℝ) ^ 81 with hz
  calc _ = pa.t * pa.v + pa.S * (pa.m + pa.N) * ((pa.v + 1) ^ pa.k * pa.sz1)
        + pa.S * pa.m * (pa.v / pa.eL) + I * ((pa.v + 1) ^ pa.k * pa.sz1) := by rw [Par.sz0]; ring
    _ ≤ I * z + I * z + I * z + I * z := by
        gcongr ?_ * ?_ + ?_ * ?_ + ?_ * ?_ + _ * ?_
        exact vp.trans (big 21 80)
    _ = I * z * 4 := by ring
    _ ≤ I * z * p := by gcongr; linarith [h.p32]
    _ = _ := by rw [hz, hu]; ring
end Num
end PlainSigFloors
