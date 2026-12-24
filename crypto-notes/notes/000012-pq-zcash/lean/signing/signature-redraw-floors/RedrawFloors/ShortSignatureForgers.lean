import RedrawFloors.MainArithmetic
import RedrawFloors.ShortSignatureForms
/-! Corollaries 17(i) and 21(i). -/
open Finset Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R] [Fintype S]

lemma Scheme.small_forger (sc : Scheme X Y M R0 R SK PK S) {pay nr} {n v q g0 r j : ℕ}
    {a τ e w P B p : ℝ} (hn : n = 2 * q * (g0 * r ^ j))
    (A : sc.Assembled pay n v q (n * r / 2) ((τ + log (v * r)) / log 2) a (8 * τ) e w nr)
    (a0 : 1 / 8 ≤ a) (v1 : 1 ≤ v) (r1 : 1 ≤ r) (hj : j * log r ≤ τ) (P1 : 1 ≤ P) (h1 : 2 * q * g0 ≤ P) (h2 : v ≤ P)
    (h3 : r ≤ P) (h4 : q ≤ P) (he : e ≤ P ^ 3 * exp τ) (hP : 40 * P ^ 4 ≤ exp τ)
    (hB : exp (18 * τ) ≤ B) (hM : exp (18 * τ) ≤ Fintype.card M) (hp : p ≤ w * (a / 2)) :
    (n : ℝ) ≤ B ∧ sc.Forges pay n B p nr := by
  have l2 := log_two_gt_d9
  have v1' : (1 : ℝ) ≤ v := by exact_mod_cast v1
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have eG : (2 : ℝ) ^ ((τ + log (v * r)) / log 2) = exp τ * (v * r) := by
    rw [rpow_def_of_pos two_pos, mul_div_cancel₀ _ (by linarith), exp_add, exp_log (by positivity)]
  have e16 : exp (2 * (8 * τ)) = exp τ ^ 16 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have e18 : exp (18 * τ) = exp τ ^ 18 := by rw [← exp_nat_mul]; norm_num
  have rj : (r : ℝ) ^ j ≤ exp τ := by
    rw [← exp_log (show (0 : ℝ) < r by linarith), ← exp_nat_mul]; exact exp_le_exp.2 hj
  rw [e18] at hB hM
  generalize exp τ = E at *
  have p1 : P ≤ P ^ 4 := le_self_pow₀ P1 (by norm_num)
  have p2 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ P1 (by norm_num)
  have p3 : P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ P1 (by norm_num)
  have E1 : 40 ≤ E := by linarith
  have n1 : (n : ℝ) ≤ P * E := by
    rw [hn]; push_cast; rw [← mul_assoc]; exact mul_le_mul h1 rj (by positivity) (by linarith)
  have f : ∀ k ≤ 17, E ^ k ≤ E ^ 17 := fun k hk => pow_le_pow_right₀ (by linarith) hk
  have E0 : 0 < E := by linarith
  have g0' : 40 * E ^ 17 ≤ E ^ 18 := by
    rw [pow_succ E 17, mul_comm]; exact mul_le_mul_of_nonneg_left E1 (by positivity)
  have E17 : 0 < E ^ 17 := by positivity
  have n2 : (n : ℝ) ≤ E ^ 2 := n1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) E0.le)
  refine ⟨by linarith [f 2 (by norm_num)], ?_⟩
  obtain ⟨F, T, t1, t2, t3, t4⟩ := A (2 * (8 * τ)) (a / 2) (Or.inr ⟨rfl, rfl⟩) (by
    rw [e16]
    have := mul_le_mul_of_nonneg_right (show 2 * (n : ℝ) ≤ E * E by nlinarith only [n1, p1, hP, E0, P1])
      (show 0 ≤ E ^ 16 by positivity)
    refine this.trans (le_trans (le_of_eq (by ring)) hM))
  refine ⟨F, T, t1.trans ?_, t2, t3, hp.trans t4⟩
  rw [eG, e16]
  have b1 : (n : ℝ) * v ≤ E ^ 2 * E := mul_le_mul n2 (by linarith) (by positivity) (by positivity)
  have b2 : 4 * (n * r / 2) * (E * (v * r)) / (a / 2) ≤ E ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have c1 : (n : ℝ) * r * (E * (v * r)) ≤ P * E * P * (E * (P * P)) := by gcongr
    have c2 := mul_le_mul_of_nonneg_right hP (show 0 ≤ E ^ 2 by positivity)
    have c3 := mul_le_mul_of_nonneg_left a0 (show 0 ≤ E ^ 3 by positivity)
    have c4 : 0 ≤ P ^ 4 * E ^ 2 := by positivity
    linarith
  have b3 : ((⌈2 * E ^ 16⌉₊ : ℕ) : ℝ) * q ≤ 3 * E ^ 16 * E := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * E ^ 16 by positivity)
    have : 1 ≤ E ^ 16 := one_le_pow₀ (by linarith)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have b4 : P ^ 3 * E ≤ E * E := mul_le_mul_of_nonneg_right (by linarith) E0.le
  linarith [f 2 (by norm_num), f 3 (by norm_num)]

/-- The common choice of τ = κ lam log 2, P = lam ^ (2 c + 5) and J. -/
lemma small_setup {ε κ lam : ℝ} {c : ℕ} (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 20) (κ2 : 8 * κ ≤ ε / 3)
    (L : Large κ (8 * c + 21) lam) :
    let τ := κ * (lam * log 2)
    40000 ≤ lam ∧ 40000 ≤ log lam ∧ 2000 * ((8 * c + 21) * log lam) ≤ τ ∧
      40 * (lam ^ (2 * c + 5)) ^ 4 ≤ exp τ ∧ exp (18 * τ) ≤ 2 ^ (ε * lam) ∧ exp (18 * τ) ≤ 2 ^ lam ∧
      ∃ J : ℕ, 1 ≤ J ∧ J * ((2 * c + 5) * log lam) ≤ τ ∧ τ ≤ 2 * (J * ((2 * c + 5) * log lam)) := by
  intro τ
  obtain ⟨Lu, Ld, Ll⟩ := L
  have l2 := log_two_gt_d9
  have big : (40000 : ℝ) ≤ 100 / κ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith only [κ0, κ1]
  have l1 : 40000 ≤ lam := by linarith
  have u1 : 40000 ≤ log lam := by linarith
  have s0 : 0 < lam * log 2 := by positivity
  have τ0 : 0 < τ := by positivity
  have D : 2000 * ((8 * c + 21) * log lam) ≤ τ := by
    have := mul_le_mul_of_nonneg_right κ1 τ0.le
    simp only [τ] at *; linarith
  have cu : 0 ≤ c * log lam := by positivity
  have ex : ∀ a : ℝ, 18 * κ ≤ a → exp (18 * τ) ≤ 2 ^ (a * lam) := fun a h => by
    rw [rpow_def_of_pos two_pos]
    have := mul_le_mul_of_nonneg_right h s0.le
    exact exp_le_exp.2 (by simp only [τ]; linarith)
  refine ⟨l1, u1, D, ?_, ex ε (by linarith), by simpa using ex 1 (by linarith), ?_⟩
  · refine le_trans (b := lam ^ (8 * c + 21)) ?_ ?_
    · rw [← pow_mul, show 8 * c + 21 = (2 * c + 5) * 4 + 1 by ring, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rw [← exp_log (show 0 < lam by linarith), ← exp_nat_mul]
      exact exp_le_exp.2 (by push_cast; linarith)
  · have d0 : 0 < (2 * c + 5) * log lam := by positivity
    have j0 : 1 ≤ τ / ((2 * c + 5) * log lam) := (one_le_div d0).2 (by linarith)
    have j1 := Nat.floor_le (show 0 ≤ τ / ((2 * c + 5) * log lam) by linarith)
    have j2 := Nat.lt_floor_add_one (τ / ((2 * c + 5) * log lam))
    have j3 := (Nat.one_le_floor_iff _).2 j0
    have j4 : (1 : ℝ) ≤ ⌊τ / ((2 * c + 5) * log lam)⌋₊ := by exact_mod_cast j3
    rw [le_div_iff₀ d0] at j1
    rw [div_lt_iff₀ d0] at j2
    exact ⟨_, j3, j1, by nlinarith only [j2, j4, d0]⟩

lemma key_poly {lam : ℝ} {c q Q0 : ℕ} (l1 : 2 ≤ lam) (hq : (q : ℝ) ≤ lam ^ c) (hQ : (Q0 : ℝ) ≤ lam ^ c) :
    2 * q * (max 1 Q0 : ℕ) ≤ lam ^ (2 * c + 5) ∧ lam ^ c ≤ lam ^ (2 * c + 5) := by
  have p1 : 1 ≤ lam ^ c := one_le_pow₀ (by linarith)
  refine ⟨?_, pow_le_pow_right₀ (by linarith) (by omega)⟩
  have a : ((max 1 Q0 : ℕ) : ℝ) ≤ lam ^ c := by push_cast; exact max_le p1 hQ
  have b : 2 ≤ lam ^ 5 := l1.trans (le_self_pow₀ (by linarith) (by norm_num))
  rw [show lam ^ (2 * c + 5) = lam ^ 5 * lam ^ c * lam ^ c by ring]
  gcongr

lemma log_scale {lam τ : ℝ} {c r j J : ℕ} (r1 : 1 ≤ r) (hr : (r : ℝ) ≤ lam ^ (2 * c + 5)) (hj : j < J)
    (hJ : J * ((2 * c + 5) * log lam) ≤ τ) : j * log r ≤ τ := by
  have r1' : (1 : ℝ) ≤ r := by exact_mod_cast r1
  have := log_le_log (by linarith) hr
  rw [log_pow] at this; push_cast at this
  exact (mul_le_mul (by exact_mod_cast hj.le) this (log_nonneg r1') (by positivity)).trans hJ

/-- (l + 3) E/(J τ) ≤ τ/2 when l E D ≤ κ³ lam³/50. -/
lemma share {κ lam τ l E D J : ℝ} (κ0 : 0 < κ) (l1 : 0 < lam) (hτ : τ = κ * (lam * log 2)) (E0 : 0 < E)
    (D0 : 0 < D) (J0 : 0 < J) (l0 : 0 ≤ l) (hJ : τ ≤ 2 * (J * D)) (hE : 2000 * E ≤ τ) (hD : 2000 * D ≤ τ) (τ1 : 1 ≤ τ)
    (h : l * E * D ≤ κ ^ 3 * lam ^ 3 / 50) : (l + 3) * E / (J * τ) ≤ τ / 2 := by
  have l2 := log_two_gt_d9
  have a : κ * lam / 2 ≤ τ := by rw [hτ]; nlinarith only [l2, mul_pos κ0 l1]
  have b := pow_le_pow_left₀ (by positivity) a 3
  have d : 2000 * E * (2000 * D) ≤ τ * τ := mul_le_mul hE hD (by positivity) (by linarith)
  have f : τ * τ ≤ τ ^ 3 := by nlinarith only [τ1]
  have g : (l + 3) * E * D ≤ τ ^ 3 / 4 := by
    have : 0 < τ ^ 3 := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ D0
  have := mul_le_mul_of_nonneg_left hJ (show 0 ≤ τ * τ by positivity)
  linarith

set_option maxHeartbeats 1000000 in
theorem short_sig_forged : ShortSigForged := by
  intro ε c hε
  obtain ⟨κ, κ0, κ1, κ2⟩ := eta_pick (show 0 < ε / 3 by linarith)
  have c0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨K, -, -, K3⟩ := large (D0 := 8 * c + 21) κ0 (by linarith)
  refine ⟨κ ^ 3 / (50 * (2 * c + 5) ^ 2), K, by positivity, ?_⟩
  intro X Y M R0 R SK PK S _ _ _ _ _ _ _ sc Q0 qS v q lam l hb hv hq hqc hQc hα hM hK hl hS hle
  obtain ⟨l1, u1, D, hP, B1, B2, J, J1, J2, J3⟩ := small_setup κ0 κ1 κ2 (K3 lam hK)
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  set τ := κ * (lam * log 2) with hτ
  have cu : 0 ≤ c * log lam := by positivity
  have τ1 : 40000 ≤ τ := by linarith
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have vq : (v : ℝ) ≤ q := by exact_mod_cast (by omega : v ≤ q)
  have J0 : (1 : ℝ) ≤ J := by exact_mod_cast J1
  have a1 := sc.alpha_le_one
  obtain ⟨k1, k2⟩ := key_poly (by linarith) hqc hQc
  have p1 : 1 ≤ lam ^ c := one_le_pow₀ (by linarith)
  have hr : 8 * q * v = ⌈2 * (q : ℝ) * v / (1 / 4)⌉₊ := by
    rw [show 2 * (q : ℝ) * v / (1 / 4) = ((8 * q * v : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  have r1 : 1 ≤ 8 * q * v := Nat.mul_pos (by omega) hv
  have r4 : ((8 * q * v : ℕ) : ℝ) ≤ lam ^ (2 * c + 5) := by
    have b : 8 ≤ lam ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    have := vq.trans hqc
    rw [show lam ^ (2 * c + 5) = lam ^ 5 * lam ^ c * lam ^ c by ring]; push_cast
    gcongr
  set s := ((sc.alpha * (l + 1) + 1) * log 2 + 2 * J) / τ with hs
  have al : 0 ≤ sc.alpha * (l + 1) := by positivity
  have al' : sc.alpha * (l + 1) ≤ l + 1 := mul_le_of_le_one_left (by linarith) a1
  have s0 : 0 < s := by positivity
  set D1 := (2 * c + 5) * log lam with hD1
  have D0 : 0 < D1 := by positivity
  set E := log (exp 1 + exp 1 * sc.alpha * v / s) with hE
  have E0 : 0 < E := log_pos (by
    have : 0 ≤ exp 1 * sc.alpha * v / s := by positivity
    linarith [exp_one_gt_d9])
  have E1 : E ≤ D1 := by
    have b1 : 1 ≤ s * D1 := by
      rw [hs, div_mul_eq_mul_div, one_le_div (by linarith)]
      have : 0 ≤ (sc.alpha * (l + 1) + 1) * log 2 * D1 := by positivity
      linarith
    have b2 : D1 ≤ lam := by
      have : τ ≤ lam := (mul_le_of_le_one_left (by positivity) (by linarith)).trans
        (mul_le_of_le_one_right (by linarith) (by linarith))
      linarith
    have b3 : exp 1 * sc.alpha * v / s ≤ 3 * lam ^ c * lam := by
      rw [div_le_iff₀ s0]
      have d1 : exp 1 * sc.alpha * v ≤ 3 * 1 * lam ^ c := by
        have := exp_one_lt_d9
        have := vq.trans hqc
        gcongr; linarith
      have d2 := mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left b2 s0.le))
        (show 0 ≤ 3 * lam ^ c by positivity)
      linarith
    have b4 : exp 1 + exp 1 * sc.alpha * v / s ≤ lam ^ (c + 2) := by
      have d := mul_le_mul_of_nonneg_right p1 (show 0 ≤ lam by linarith)
      rw [pow_add]; nlinarith only [b3, d, l1, exp_one_lt_d9]
    have := log_le_log (by positivity) b4
    rw [log_pow] at this; push_cast at this; linarith
  have sh := share (E := E) κ0 (by linarith) hτ E0 D0 (by linarith) hl J3 (by linarith) (by linarith) (by linarith) (by
    have b1 : 0 < logb 2 lam := logb_pos (by norm_num) (by linarith)
    have b2 : log lam ≤ logb 2 lam := le_div_self (by linarith) (by linarith) (by linarith)
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hle
    have b3 : E * D1 ≤ ((2 * c + 5) * logb 2 lam) * ((2 * c + 5) * logb 2 lam) := by
      have : D1 ≤ (2 * c + 5) * logb 2 lam := mul_le_mul_of_nonneg_left b2 (by positivity)
      exact mul_le_mul (E1.trans this) this D0.le (by positivity)
    have := mul_le_mul_of_nonneg_left b3 hl
    linarith)
  obtain ⟨j, hj, A⟩ := sc.redraw_floor_best Q0 qS v q (max 1 Q0) (8 * q * v) J l (1 / 4)
    ((τ + log (v * (8 * q * v : ℕ))) / log 2) τ s (8 * τ) hb hv hq hl hS (le_max_left _ _)
    ((le_max_right 1 Q0).trans (Nat.le_mul_of_pos_left _ (by omega))) (by norm_num) (by linarith) hr J1
    (by rw [div_mul_cancel₀ _ (by linarith)]; ring) (by linarith) hs (by
      have b1 : s / J * E ≤ (l + 3) * E / (J * τ) + 2 * (E / τ) := by
        have : s / J * E = (sc.alpha * (l + 1) + 1) * log 2 * E / (J * τ) + 2 * (E / τ) := by
          rw [hs]; field_simp
        rw [this]
        gcongr
        nlinarith only [al, al', l3]
      have b2 : E / τ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have b3 := mul_le_mul_of_nonneg_right (show 1 / 4 ≤ sc.alpha - 1 / 4 by linarith) (show 0 ≤ 8 * τ by linarith)
      linarith)
  exact ⟨_, sc.small_forger rfl (A _ rfl) (by linarith) hv r1 (log_scale r1 r4 hj J2) (p1.trans k2) k1
    ((vq.trans hqc).trans k2) r4 (hqc.trans k2) (by positivity) hP B1 (B2.trans hM) (by linarith)⟩

set_option maxHeartbeats 1000000 in
theorem short_sig_forged_fixed : ShortSigForgedFixed := by
  intro ε c hε
  obtain ⟨κ, κ0, κ1, κ2⟩ := eta_pick (show 0 < ε / 3 by linarith)
  have c0 : (0 : ℝ) ≤ c := by positivity
  obtain ⟨K, -, -, K3⟩ := large (D0 := 8 * c + 21) κ0 (by linarith)
  refine ⟨κ ^ 3 / (50 * (2 * c + 5)), K, by positivity, ?_⟩
  intro X Y M R0 R SK PK S C _ _ _ _ _ _ _ _ sc lawC VerC Q0 qS v q lam l b1 b2 b3 hdq hv hq hqc hQc hα hM hK hl
    hS hle
  obtain ⟨m1, m0, m2, -, -, F⟩ := sc.redraw_floor_coins C lawC VerC (1 / 4) (by norm_num)
  set sc' := sc.thresh lawC VerC (1 / 4)
  obtain ⟨l1, u1, D, hP, B1, B2, J, J1, J2, J3⟩ := small_setup κ0 κ1 κ2 (K3 lam hK)
  have l2 := log_two_gt_d9
  have l3 := log_two_lt_d9
  set τ := κ * (lam * log 2) with hτ
  have cu : 0 ≤ c * log lam := by positivity
  have τ1 : 40000 ≤ τ := by linarith
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have vq : (v : ℝ) ≤ q := by exact_mod_cast (by omega : v ≤ q)
  have J0 : (1 : ℝ) ≤ J := by exact_mod_cast J1
  have a1 := sc'.alpha_le_one
  have a0 : 1 / 4 ≤ sc'.alpha := by linarith
  obtain ⟨k1, k2⟩ := key_poly (by linarith) hqc hQc
  have p1 : 1 ≤ lam ^ c := one_le_pow₀ (by linarith)
  set D1 := (2 * c + 5) * log lam with hD1
  have D0 : 0 < D1 := by positivity
  have lb : log lam ≤ logb 2 lam := le_div_self (by linarith) (by linarith) (by linarith)
  have κ3 : κ ^ 3 ≤ 1 := pow_le_one₀ κ0.le (by linarith)
  have lD : l * 1 * D1 ≤ κ ^ 3 * lam ^ 3 / 50 := by
    rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hle
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lb (show (0 : ℝ) ≤ 2 * c + 5 by positivity)) hl
    linarith
  have lam3 : lam ≤ lam ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have l4 : l + 3 ≤ lam ^ 3 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ D1 by linarith) hl
    have := mul_le_of_le_one_left (show 0 ≤ lam ^ 3 by linarith) κ3
    linarith
  have sh := share (E := 1) κ0 (by linarith) hτ one_pos D0 (by linarith) hl J3 (by linarith) (by linarith)
    (by linarith) lD
  set γ0 := τ / log 2 + 1 with hγ0
  have eγ : (γ0 - 1) * log 2 = τ := by rw [hγ0, add_sub_cancel_right, div_mul_cancel₀ _ (by linarith)]
  have eG : (2 : ℝ) ^ γ0 = exp τ * 2 := by
    rw [rpow_def_of_pos two_pos, show log 2 * γ0 = τ + log 2 by linarith, exp_add, exp_log two_pos]
  set l' := (sc'.alpha * (l + 2) + 1) * log 2 with hl'
  have al : 0 ≤ sc'.alpha * (l + 2) := by positivity
  have al' : sc'.alpha * (l + 2) ≤ l + 2 := mul_le_of_le_one_left (by linarith) a1
  have l5 : l' ≤ l + 3 := by nlinarith only [al, al', l3, hl']
  have l6 : 0 ≤ l' := by positivity
  set m := max 1 (l' / ((γ0 - 1) * log 2)) with hmx
  have m3 : 1 ≤ m := le_max_left _ _
  have m4 : m ≤ lam ^ 3 := max_le (by linarith) (by
    rw [eγ]; exact (div_le_self l6 (by linarith)).trans (by linarith))
  set r := ⌈2 * q * m / (1 / 8)⌉₊ with hr
  have qm : 1 ≤ q * m := one_le_mul_of_one_le_of_one_le (by linarith) m3
  have r1 : 1 ≤ r := Nat.ceil_pos.2 (by linarith)
  have r4 : (r : ℝ) ≤ lam ^ (2 * c + 5) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (q : ℝ) * m / (1 / 8) by linarith)
    rw [← hr] at this
    refine le_trans (b := 17 * q * m * 1) (by linarith) ?_
    have b : 17 ≤ lam ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    rw [show lam ^ (2 * c + 5) = lam ^ 2 * lam ^ c * lam ^ 3 * lam ^ c by ring]
    gcongr
  obtain ⟨ζ, w, z0, z1, z2⟩ := F Q0 qS v q (max 1 Q0) r l (1 / 8) γ0 l' ⟨b1, b2, fun k m s => ((m1 k m s).2 v).2 (b3 k m s)⟩
    (fun k m s f g => by rw [(m1 k m s).1, (m1 k m s).1]; exact hdq k m s f g) hv hq hS (le_max_left _ _)
    ((le_max_right 1 Q0).trans (Nat.le_mul_of_pos_left _ (by omega))) (by norm_num) (by linarith)
    (by nlinarith only [eγ, τ1, l3, l2]) hl' hr
  rw [eγ] at z1
  obtain ⟨j, hj, hjc⟩ := exists_le_of_sum_le (s := range J) (nonempty_range_iff.2 (by omega))
    (f := fun j => ζ j + τ * w j) (g := fun _ => (l + 3) / J) (by
      rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (show (J : ℝ) ≠ 0 by linarith)]; linarith [z1 J])
  have A := z2 j _ ((τ + log (v * r)) / log 2) τ (8 * τ) rfl (by rw [div_mul_cancel₀ _ (show log 2 ≠ 0 by linarith)]; ring)
    (by linarith) (by
      have d1 : (ζ j + 2) / τ + w j = (ζ j + τ * w j) / τ + 2 / τ := by field_simp; ring
      have d2 : (ζ j + τ * w j) / τ ≤ (l + 3) * 1 / (J * τ) := by
        rw [show (l + 3) * 1 / (J * τ) = (l + 3) / J / τ by rw [mul_one, div_div]]
        exact div_le_div_of_nonneg_right hjc (show 0 ≤ τ by linarith)
      have d3 : 2 / τ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have d4 := mul_le_mul_of_nonneg_right (show 1 / 8 ≤ sc'.alpha - 1 / 8 by linarith) (show 0 ≤ 8 * τ by linarith)
      have d5 : ((ζ j + 2) / τ + w j + 2) * log 2 ≤ τ * 1 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith)
  have vP := (vq.trans hqc).trans k2
  obtain ⟨g1, F', T, g2, g3, g4, g5⟩ := sc'.small_forger (p := 1 / 250) rfl A (by linarith) hv r1 (log_scale r1 r4 (mem_range.1 hj) J2) (p1.trans k2) k1
    vP r4 (hqc.trans k2) (by
      have d1 : 1 ≤ exp τ := one_le_exp (by linarith)
      have d2 : 18 ≤ lam ^ (2 * c + 5) := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
      have d3 : 18 * v * v * exp τ ≤ lam ^ (2 * c + 5) * lam ^ (2 * c + 5) * lam ^ (2 * c + 5) * exp τ := by gcongr
      have d4 := mul_le_mul v1 d1 zero_le_one (show (0 : ℝ) ≤ v by linarith)
      have d5 := mul_le_mul_of_nonneg_left d4 (show (0 : ℝ) ≤ v by linarith)
      rw [eG]; linarith) hP B1 (B2.trans hM) (by linarith)
  exact ⟨_, g1, F', T, g2, g3, g4, m0 F' ▸ g5⟩
end PlainSigFloors
#print axioms PlainSigFloors.short_sig_forged
#print axioms PlainSigFloors.short_sig_forged_fixed
