import RedrawFloors.MainArithmetic
import RedrawFloors.AsymptoticFloors
/-! Parts (a) and (b) of the main theorem. -/
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors

theorem asymptotic_floor_const : LogQueryFloorConst := by
  intro ε hε
  obtain ⟨η, η0, η1, η2⟩ := eta_pick hε
  obtain ⟨N0, H⟩ := asymptotic_floor η η0
  refine ⟨(N0 + 1) ^ 2 + ⌈exp (2 / η)⌉₊, η, η0, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc Q0 qS v q T lam hb hQ hq hq1 hα hM hT hS hL
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  have T1 : exp (2 / η) ≤ T := Nat.ceil_le.1 (by omega)
  have X3 : (0 : ℝ) < T := (exp_pos _).trans_le T1
  have X4 : 2 ≤ η * log T := (div_le_iff₀' η0).1 ((le_log_iff_exp_le X3).2 T1)
  have X0 : 0 < log (T : ℝ) := by nlinarith only [X4, η0]
  have X2 : log T ≤ lam * log 2 := by
    have := log_le_log X3 hS
    rwa [log_rpow two_pos] at this
  have l1 : 0 < lam := by nlinarith only [X2, X0, l2]
  refine ⟨?_, fun hη => ?_⟩
  swap
  · rw [logb, div_le_iff₀ (by linarith)] at hη
    have s0 : 0 < lam * log 2 := by positivity
    have a : η * (lam * log 2) ≤ lam * log 2 / 20 := by nlinarith only [η1, s0]
    have h := H X Y M R0 R SK PK S sc Q0 qS v q T lam hb hQ hq hq1 hα hM
      (by have : N0 + 1 ≤ (N0 + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
          omega) (by
        rw [← exp_log X3, ← exp_nat_mul, rpow_def_of_pos two_pos]
        exact exp_le_exp.2 (by push_cast; linarith)) hL
    have w0 : 0 < lam * log 2 - log T := by linarith
    have r : 3 * log T / (lam * log 2 - log T) ≤ 4 * η := by
      have := mul_le_mul_of_nonneg_left (show log T ≤ lam * log 2 / 20 by linarith) η0.le
      have : 0 < η * (lam * log 2) := by positivity
      rw [div_le_iff₀ w0]; linarith
    have r0 : 0 ≤ 3 * log T / (lam * log 2 - log T) := by positivity
    refine le_trans ?_ (le_trans (div_le_div_of_nonneg_left (b := log 2 * (1 + 4 * η))
      (mul_nonneg (mul_nonneg (by linarith) s0.le) X0.le) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) h)
    have P : 0 < lam * log T := by positivity
    have b4 : (log 2 - ε) * lam * logb 2 T = lam * log T - ε * (lam * log T) / log 2 := by
      rw [logb]; field_simp
    have b5 : ε * (lam * log T) ≤ ε * (lam * log T) / log 2 := le_div_self (by positivity) (by linarith) (by linarith)
    have b6 := mul_le_mul_of_nonneg_right η2 P.le
    have b7 : (1 - 8 * η) * (lam * log T) ≤ (1 - η) * (lam * log 2) * log T / (log 2 * (1 + 4 * η)) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right (show (1 - 8 * η) * (1 + 4 * η) ≤ 1 - η by nlinarith only [η0])
        (show 0 ≤ lam * log T * log 2 by positivity)
      linarith
    rw [b4]; linarith
  set N := Nat.sqrt T
  have a1 : N0 + 1 ≤ N := Nat.le_sqrt'.2 (by omega)
  have a2 : (N : ℝ) ^ 2 ≤ T := by exact_mod_cast Nat.sqrt_le' T
  have a3 : (T : ℝ) ≤ (N + 1) ^ 2 := by exact_mod_cast (Nat.lt_succ_sqrt' T).le
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h := H X Y M R0 R SK PK S sc Q0 qS v q N lam hb hQ hq hq1 hα hM (by omega) (a2.trans hS)
    fun A t h1 h2 => hL A t h1 fun k => (h2 k).monoN (Nat.sqrt_le_self T)
  have xs : 2 * log (N : ℝ) ≤ lam * log 2 := by
    have := log_le_log (by positivity) (a2.trans hS)
    rw [log_pow, log_rpow two_pos] at this; exact_mod_cast this
  have lT : log (T : ℝ) ≤ 2 * (log N + 1) := by
    have := log_le_log (by linarith) (a3.trans (show ((N : ℝ) + 1) ^ 2 ≤ (2 * N) ^ 2 by gcongr; linarith))
    rw [log_pow, log_mul two_ne_zero (by linarith)] at this
    push_cast at this; linarith
  have x0 : 0 ≤ log (N : ℝ) := log_nonneg N1
  have s0 : 0 < lam * log 2 := by positivity
  set x := log (N : ℝ)
  have w0 : 0 < lam * log 2 - x := by linarith
  have r : 3 * x / (lam * log 2 - x) ≤ 3 := by rw [div_le_iff₀ w0]; linarith
  have r0 : 0 ≤ 3 * x / (lam * log 2 - x) := by positivity
  have b1 : (1 - η) * (lam * log 2) * x / (log 2 * 4) ≤ q :=
    le_trans (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by linarith) s0.le) x0) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) h
  have b2 : (1 - η) * (lam * log 2) * x / (log 2 * 4) = (1 - η) * lam * x / 4 := by field_simp
  have b3 := mul_le_mul_of_nonneg_left (show (1 - η) * log T / 2 ≤ x by linarith)
    (show 0 ≤ (1 - η) * lam from mul_nonneg (by linarith) (by linarith))
  have b4 : (log 2 / 8 - ε) * lam * logb 2 T = lam * log T / 8 - ε * (lam * log T) / log 2 := by
    rw [logb]; field_simp
  have P : 0 < lam * log T := by positivity
  have b5 : ε * (lam * log T) ≤ ε * (lam * log T) / log 2 := le_div_self (by positivity) (by linarith) (by linarith)
  have b6 := mul_le_mul_of_nonneg_right η2 P.le
  have b7 : 0 ≤ η * η * (lam * log T) := by positivity
  have b8 : 0 ≤ η * (lam * log T) := by positivity
  rw [b4]; linarith

theorem main_b : MainB := by
  intro ε c hε
  obtain ⟨T0, η, -, H⟩ := asymptotic_floor_const ε hε
  have D1 : (1 : ℝ) ≤ T0 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T0]
  obtain ⟨K, -, K2, K3⟩ := large one_pos D1
  refine ⟨K, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc Q0 qS v q T lam hm hR hL
  have u := (K3 lam hR.1).u
  norm_num at u
  obtain ⟨X1, -, X3⟩ := hR.nats one_pos K2 (by linarith) D1
  have := log_le_sub_one_of_pos (show (0 : ℝ) < T by linarith)
  exact (H X Y M R0 R SK PK S sc Q0 qS v q T lam hm.bounds hm.gen hm.run (by have := hm.run; have := hm.ver; omega)
    hm.complete hm.msgs (by exact_mod_cast (show (T0 : ℝ) ≤ T by nlinarith only [X1, u, this, D1])) hR.2.2 hL).1

/-- The bound of Theorem 13 at θ = 1/(z t), t = ln z, γ₁ = η s. -/
lemma theta_num {η t z v q k Λ s ld : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 20) (t1 : 100 / η ^ 2 ≤ t) (z1 : 1 ≤ z)
    (hz : log z = t) (v0 : 0 < v) (hq : q = z * v) (k0 : 0 ≤ k) (hk : k ≤ v) (Λ0 : 0 < Λ) (s1 : 9 ≤ η * s)
    (hld : ld ≤ s) :
    let θ := 1 / (z * t)
    let y := log (1 / θ)
    0 < θ ∧ θ ≤ 1 ∧ log 2 + 3 * θ * (1 + y) / (η * s) + (v * y ^ 2 / 2 + θ * q * (y + 2) ^ 2 / 2 + k) / Λ
      + 3 * θ * (1 + y) * ((q + k) / Λ) * ld / (η * s) ≤ 2 + v * t ^ 2 * (1 + 6 * η) / (2 * Λ) := by
  intro θ y
  have t2 : 100 ≤ t * η ^ 2 := (div_le_iff₀ (by positivity)).1 t1
  have η2 : η ^ 2 ≤ η / 20 := by nlinarith only [η0, η1]
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) t1
  have t3 : 2000 ≤ t * η := by nlinarith only [t2, η2, t0]
  have t4 : 2 ≤ t := by nlinarith only [t3, η1, t0]
  have zt : t ≤ z * t := le_mul_of_one_le_left t0.le z1
  have θ0 : 0 < θ := by positivity
  have θt : θ * t ≤ 1 := by
    simp only [θ]; rw [one_div, inv_mul_eq_div, div_le_one (by linarith)]; exact zt
  have θ1 : θ ≤ 1 := by nlinarith only [θt, t4, θ0]
  have ey : y = t + log t := by simp only [y, θ]; rw [one_div_one_div, log_mul (by linarith) t0.ne', hz]
  have lt0 : 0 ≤ log t := log_nonneg (by linarith)
  have lt1 : log t ≤ η * t := by
    have r0 : 0 < √t := sqrt_pos.2 t0
    have r2 := log_le_sub_one_of_pos r0
    rw [log_sqrt t0.le] at r2
    have r3 : √t * √t = t := mul_self_sqrt t0.le
    have r1 : 10 ≤ √t * η := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith only [r3, t2]
    nlinarith only [r1, r2, r3, r0]
  have ηt : η * t ≤ t / 20 := by nlinarith only [η1, t0]
  have y1 : y ≤ (1 + η) * t := by linarith
  have y0 : 0 ≤ y := by linarith
  have y2 : y + 2 ≤ 3 * t := by linarith
  have θq : θ * q * t = v := by simp only [θ]; rw [hq]; field_simp
  have s0 : 0 < η * s := by linarith
  refine ⟨θ0, θ1, ?_⟩
  have T2 : 3 * θ * (1 + y) / (η * s) ≤ 1 := by
    rw [div_le_one s0]; nlinarith only [θt, y2, θ0, s1]
  have vt : 0 < v * t := by positivity
  have a1 : v * y ^ 2 ≤ v * ((1 + η) * t) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 y1 2) v0.le
  have θq0 : 0 ≤ θ * q := by rw [hq]; positivity
  have a2 : θ * q * (y + 2) ^ 2 ≤ 9 * (v * t) := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) y2 2) θq0
    have e : θ * q * (3 * t) ^ 2 = 9 * (θ * q * t * t) := by ring
    rw [e, θq] at this; exact this
  have a3 : 2000 * (v * t) ≤ η * (v * t ^ 2) := by nlinarith only [t3, vt]
  have a4 : v ≤ v * t := le_mul_of_one_le_right v0.le (by linarith)
  have vq : v ≤ q := by rw [hq]; exact le_mul_of_one_le_left v0.le z1
  have T4 : 3 * θ * (1 + y) * ((q + k) / Λ) * ld / (η * s) ≤ η * (v * t ^ 2) / 2 / Λ := by
    have b0 : 0 ≤ 3 * θ * (1 + y) * ((q + k) / Λ) := by have : 0 ≤ q + k := by linarith
                                                        positivity
    have b1 : 3 * θ * (1 + y) * ((q + k) / Λ) * ld / (η * s) ≤ 3 * θ * (1 + y) * ((q + k) / Λ) * s / (η * s) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hld b0) s0.le
    have sp : s ≠ 0 := by rintro rfl; simp at s0
    have b2 : 3 * θ * (1 + y) * ((q + k) / Λ) * s / (η * s) = 3 * (θ * (q + k)) * (1 + y) / η / Λ := by
      field_simp
    refine b1.trans (b2.le.trans (div_le_div_of_nonneg_right ?_ Λ0.le))
    have b3 : θ * (q + k) * (1 + y) ≤ 2 * (θ * q) * (3 * t) :=
      mul_le_mul (by nlinarith only [θ0, hk, vq]) (by linarith) (by linarith) (by linarith)
    have b4 : 100 * (v * t) ≤ η * η * (v * t ^ 2) := by nlinarith only [t2, vt]
    rw [div_le_iff₀ η0]; linarith
  have T3 : (v * y ^ 2 / 2 + θ * q * (y + 2) ^ 2 / 2 + k) / Λ ≤ (v * t ^ 2 * (1 + 5 * η) / 2) / Λ := by
    refine div_le_div_of_nonneg_right ?_ Λ0.le
    have := mul_le_mul_of_nonneg_right η2 (show 0 ≤ v * t ^ 2 by positivity)
    have : 0 ≤ η * (v * t ^ 2) := by positivity
    linarith
  have e : v * t ^ 2 * (1 + 6 * η) / (2 * Λ) = (v * t ^ 2 * (1 + 5 * η) / 2) / Λ + η * (v * t ^ 2) / 2 / Λ := by
    field_simp; ring
  linarith [log_two_lt_d9]

set_option maxHeartbeats 1000000 in
theorem main_a : MainA := by
  intro ε c hε
  obtain ⟨η, η0, η1, η2⟩ := eta_pick (show 0 < ε / 3 by linarith)
  have c0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨K, K1, K2, K3⟩ := large (D0 := 2 * c + 4) η0 (by linarith)
  refine ⟨K, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ sc Q0 qS v q qs lam hm hR hL hz
  obtain ⟨Lu, Ld, Ll⟩ := K3 lam hR.1
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  have big : 2000 / η ≤ 100 / η ^ 2 := by
    rw [div_le_div_iff₀ η0 (by positivity)]; nlinarith only [η0, η1]
  have big' : (40000 : ℝ) ≤ 2000 / η := by rw [le_div_iff₀ η0]; linarith
  have lamη : 2000 ≤ lam * η := (div_le_iff₀ η0).1 (big.trans Ll)
  have l1 : 40000 ≤ lam := by linarith
  have u1 : 40000 ≤ log lam := by linarith
  obtain ⟨X1, X2, X3⟩ := hR.nats η0 K2 (by linarith) (by linarith)
  have X0 := log_pos X3
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hm.ver
  have vq : (v : ℝ) ≤ q := by exact_mod_cast (by have := hm.run; omega : v ≤ q)
  have q1 := hm.low
  have q0 : (0 : ℝ) < q := by linarith
  have cu : 0 ≤ c * log lam := by positivity
  set s := lam * log 2 with hs
  have ηs : 1000 ≤ η * s := by nlinarith only [lamη, l2, hs]
  have Ds : (2 * c + 4) * log lam ≤ η * s / 2000 := by nlinarith only [Ld, ηs, η1]
  set z := (q : ℝ) / v with hzd
  have z1 : 1 ≤ z := (one_le_div (by linarith)).2 vq
  have t1 : 100 / η ^ 2 ≤ log z := (le_log_iff_exp_le (by linarith)).2 (K1.trans hz)
  set n0 := ⌈z⌉₊ with hn0
  have n1 : z ≤ n0 := Nat.le_ceil _
  have n2 : (n0 : ℝ) ≤ q := by exact_mod_cast Nat.ceil_le.2 (div_le_self (by positivity) v1)
  have n3 : log (n0 : ℝ) ≤ η * log qs := by
    have := log_le_log (by linarith) (n2.trans hm.poly)
    rw [log_pow] at this; linarith
  have E1 : 1 ≤ exp ((1 - 2 * η) * s) := one_le_exp (mul_nonneg (by linarith) (by positivity))
  set N := min qs ⌊exp ((1 - 2 * η) * s)⌋₊ with hN
  have N1 : (N : ℝ) ≤ exp ((1 - 2 * η) * s) :=
    le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le (by positivity))
  have ηX : η * log qs ≤ η * s := mul_le_mul_of_nonneg_left X2 η0.le
  have ηX0 : 0 ≤ η * log qs := by positivity
  have ηX1 : η * log qs ≤ log qs / 20 := by nlinarith only [η1, X0]
  have N2 : 0 < (N : ℝ) ∧ (1 - 3 * η) * log qs ≤ log N := by
    rcases min_choice qs ⌊exp ((1 - 2 * η) * s)⌋₊ with e | e <;> rw [hN, e]
    · exact ⟨by linarith, by linarith⟩
    · have a := Nat.lt_floor_add_one (exp ((1 - 2 * η) * s))
      have b : (1 : ℝ) ≤ ⌊exp ((1 - 2 * η) * s)⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).2 E1
      have d := log_le_log (exp_pos _) (show exp ((1 - 2 * η) * s) ≤ 2 * ⌊exp ((1 - 2 * η) * s)⌋₊ by linarith)
      rw [log_exp, log_mul two_ne_zero (by linarith)] at d
      have f := mul_le_mul_of_nonneg_left X2 (show 0 ≤ 1 - 3 * η by linarith)
      exact ⟨by linarith, by linarith⟩
  have Λ1 : (1 - 4 * η) * log qs ≤ log ((N : ℝ) / n0) := by
    rw [log_div N2.1.ne' (by linarith)]; linarith [N2.2]
  have Λ0 : 0 < log ((N : ℝ) / n0) := by linarith
  have nN : n0 < N := by
    have := (log_pos_iff (by positivity)).1 Λ0
    rw [one_lt_div (by linarith)] at this; exact_mod_cast this
  set W := budget 1 lam with hW
  have W0 : 0 < W := by rw [hW, budget]; positivity
  have p1 : 1 ≤ lam ^ c := one_le_pow₀ (by linarith)
  have B1 := log_budget (m := c + 1) (a := 1) (z := 3 * q) (lam := lam) (by linarith) (by linarith) (by positivity)
    (by rw [pow_succ]; nlinarith only [hm.poly, p1, l1])
  have B2 := log_budget (m := 2 * c + 1) (a := 1) (z := 4 * q ^ 2) (lam := lam) (by linarith) (by linarith)
    (by positivity) (by
      rw [show lam ^ (2 * c + 1) = lam * (lam ^ c) ^ 2 by ring]
      have := hm.poly
      gcongr; linarith)
  rw [← hW] at B1 B2
  push_cast at B1 B2
  have pl : 4 * N * q * (q * exp (η * s)) ≤ W := by
    have a : exp ((1 - 2 * η) * s + η * s) ≤ W / (4 * q ^ 2) :=
      (le_log_iff_exp_le (by positivity)).1 (by linarith)
    rw [exp_add, le_div_iff₀ (by positivity)] at a
    have b := mul_le_mul_of_nonneg_right N1 (show 0 ≤ exp (η * s) * (4 * q ^ 2) by positivity)
    linarith
  have e1 : 1 ≤ q * exp (η * s) := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp (by linarith))
  have Nq : 4 * N * q ≤ W := le_trans (le_mul_of_one_le_right (by positivity) e1) pl
  have N3 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have Nq1 : (N : ℝ) ≤ N * q := le_mul_of_one_le_right (by positivity) (by linarith)
  have Nq2 : (q : ℝ) ≤ N * q := le_mul_of_one_le_left (by positivity) N3
  have hQ : (Q0 : ℝ) ≤ q := by exact_mod_cast hm.gen
  have Ws : W ≤ 2 ^ lam := by
    rw [hW, budget, div_le_iff₀ (by linarith)]
    nlinarith only [rpow_pos_of_pos two_pos lam, l1]
  have ld : log (Q0 + q * N) ≤ s := by
    have := log_le_log (by positivity) (show (Q0 : ℝ) + q * N ≤ 2 ^ lam by linarith)
    rwa [log_rpow two_pos] at this
  obtain ⟨θ0, θ1, hh⟩ := theta_num (k := Q0 / n0) (q := q) (v := v) η0 η1 t1 z1 rfl (by linarith)
    (by rw [hzd]; field_simp) (by positivity) (by
      rw [div_le_iff₀ (by linarith)]
      rw [hzd, div_le_iff₀ (by linarith)] at n1; linarith) Λ0 (by linarith) ld
  set γ := (η * s + log q) / log 2 with hγ
  have eγ : γ * log 2 - log q = η * s := by rw [hγ, div_mul_cancel₀ _ (by linarith)]; ring
  have eG : (2 : ℝ) ^ γ = q * exp (η * s) := by
    rw [rpow_def_of_pos two_pos, show log 2 * γ = log q + η * s by linarith, exp_add, exp_log (by linarith)]
  set h := 2 + v * log z ^ 2 * (1 + 6 * η) / (2 * log ((N : ℝ) / n0)) with hhd
  have h0 : 0 ≤ h := by positivity
  have key : log (W / (3 * q)) < h + 1 := by
    by_contra hc
    obtain ⟨t1, t2, t3, t4⟩ := tries_fit (lam := lam) (a := 1) (by linarith) one_pos le_rfl (by linarith) h0 (not_lt.1 hc)
    obtain ⟨n, -, hn, A, T, hT, hA, hw⟩ := sc.weighted_floor_theta Q0 qS v q n0 N γ h _ hm.bounds hm.run
      (by exact_mod_cast (show (1 : ℝ) ≤ q by linarith)) (by exact_mod_cast z1.trans n1) nN θ0 θ1
      (by rw [eγ]; linarith) (by rw [eγ, hm.complete, one_mul]; exact hh) (by
        refine le_trans ?_ hm.msgs
        rw [two_mul lam, rpow_add two_pos]
        exact mul_le_mul (by linarith) (by linarith) (exp_pos _).le (by positivity))
    have lv := hL A (T + 1) (by omega) fun k => ((hA k).monoN (hn.trans (min_le_left _ _))).mono (by omega)
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
    rw [hm.complete] at hw
    refine level_clash (lam := lam) (a := 1) (by linarith) one_pos h0 t3 ?_
      (le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hw) lv
    have a1 : (n : ℝ) * v ≤ N * q := mul_le_mul hn' vq (by positivity) (by positivity)
    have a2 := mul_le_mul_of_nonneg_right hn' (show 0 ≤ q * (q * exp (η * s)) by positivity)
    rw [eG] at hT
    push_cast; linarith
  have f1 : (1 - η) * s ≤ v * log z ^ 2 * (1 + 6 * η) / (2 * log ((N : ℝ) / n0)) := by linarith
  rw [le_div_iff₀ (by positivity)] at f1
  have s0 : 0 < s := by positivity
  have f2 := mul_le_mul_of_nonneg_left Λ1 (show 0 ≤ (1 - η) * s from mul_nonneg (by linarith) s0.le)
  have P : 0 < s * log qs := by positivity
  have f3 := mul_le_mul_of_nonneg_right (show (1 - 11 * η) * (1 + 6 * η) ≤ (1 - η) * (1 - 4 * η) by
    nlinarith only [η0]) P.le
  have f4 : 2 * (1 - 11 * η) * (s * log qs) ≤ v * log z ^ 2 :=
    le_of_mul_le_mul_right (by linarith) (show 0 < 1 + 6 * η by linarith)
  have f5 := mul_le_mul_of_nonneg_right (show 2 - ε ≤ 2 * (1 - 11 * η) by linarith) P.le
  refine le_of_mul_le_mul_right ?_ (show 0 < log 2 ^ 2 by positivity)
  have g1 : (2 - ε) * lam * logb 2 qs * log 2 ^ 2 = (2 - ε) * (s * log qs) := by rw [logb, hs]; field_simp
  have g2 : v * logb 2 z ^ 2 * log 2 ^ 2 = v * log z ^ 2 := by rw [logb]; field_simp
  rw [g1, g2]; linarith
end PlainSigFloors
#print axioms PlainSigFloors.main_a
#print axioms PlainSigFloors.main_b
#print axioms PlainSigFloors.asymptotic_floor_const
