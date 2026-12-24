import RedrawFloors.MainStatements
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Arithmetic shared by the parts of the main theorem. -/
open Finset Real
noncomputable section
namespace PlainSigFloors

lemma eta_pick {ε : ℝ} (h : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 20 ∧ 8 * η ≤ ε :=
  ⟨min (1 / 20) (ε / 8), by positivity, min_le_left _ _, by linarith [min_le_right (1 / 20) (ε / 8)]⟩

/-- What largeness gives, in nats: u = ln lam, s = lam ln 2, D = D0 u. -/
structure Large (η D0 lam : ℝ) : Prop where
  u : 100 / η ^ 2 ≤ log lam
  d : D0 * log lam ≤ η ^ 2 * (lam * log 2) / 100
  lam : 100 / η ^ 2 ≤ lam

lemma large {η D0 : ℝ} (η0 : 0 < η) (D1 : 1 ≤ D0) : ∃ K : ℝ, exp (100 / η ^ 2) ≤ K ∧ D0 / η ≤ K ∧
    ∀ lam, K ≤ lam → Large η D0 lam := by
  have l2 := log_two_gt_d9
  refine ⟨exp (100 / η ^ 2) + D0 / η + (400 * D0 / η ^ 2) ^ 2, ?_, ?_, fun lam h => ?_⟩
  · have : 0 ≤ D0 / η := by positivity
    nlinarith [sq_nonneg (400 * D0 / η ^ 2)]
  · nlinarith [sq_nonneg (400 * D0 / η ^ 2), exp_pos (100 / η ^ 2)]
  have a : 0 ≤ D0 / η := by positivity
  have b := sq_nonneg (400 * D0 / η ^ 2)
  have c := exp_pos (100 / η ^ 2)
  have lam0 : 0 < lam := by linarith
  have u : 100 / η ^ 2 ≤ log lam := (le_log_iff_exp_le lam0).2 (by linarith)
  refine ⟨u, ?_, u.trans (by linarith [log_le_sub_one_of_pos lam0])⟩
  have r0 : 0 < √lam := sqrt_pos.2 lam0
  have r1 : 400 * D0 / η ^ 2 ≤ √lam := le_sqrt_of_sq_le (by linarith)
  have r2 : log lam ≤ 2 * √lam := by
    have := log_le_sub_one_of_pos r0
    rw [log_sqrt lam0.le] at this; linarith
  have r3 : √lam * √lam = lam := mul_self_sqrt lam0.le
  rw [div_le_iff₀ (by positivity)] at r1
  have r4 := mul_le_mul_of_nonneg_right r1 r0.le
  have r5 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ D0 by linarith)
  have r6 : η ^ 2 * lam * (1 / 2) ≤ η ^ 2 * lam * log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

lemma Range.nats {K lam η D0 : ℝ} {qs : ℕ} (h : Range K lam qs) (η0 : 0 < η) (hK : D0 / η ≤ K)
    (u : 0 < log lam) (D1 : 1 ≤ D0) :
    D0 * log lam ≤ η * log qs ∧ log qs ≤ lam * log 2 ∧ (1 : ℝ) < qs := by
  have l2 := log_two_gt_d9
  obtain ⟨-, h2, h3⟩ := h
  rw [logb, logb, ← mul_div_assoc, div_le_div_iff_of_pos_right (by linarith)] at h2
  rw [div_le_iff₀ η0] at hK
  have a : D0 * log lam ≤ η * log qs := by nlinarith
  have b : 0 < log (qs : ℝ) := by nlinarith [mul_pos (show 0 < D0 by linarith) u]
  have c : (1 : ℝ) < qs := (log_pos_iff (by positivity)).1 b
  refine ⟨a, ?_, c⟩
  have := log_le_log (by linarith) h3
  rwa [log_rpow two_pos] at this

/-- The budget per kind of call that a forger of success 0.3 a/lam can spend. -/
def budget (a lam : ℝ) : ℝ := 0.05 * a * 2 ^ lam / lam

lemma tries_fit {lam a h q : ℝ} (l1 : 1 ≤ lam) (a0 : 0 < a) (a1 : a ≤ 1) (q1 : 1 ≤ q) (h0 : 0 ≤ h)
    (hh : h + 1 ≤ log (budget a lam / (3 * q))) :
    (⌈2 * exp (h + 1)⌉₊ : ℕ) * q ≤ budget a lam ∧ exp (h + 1) ≤ budget a lam ∧ h + 1 ≤ lam ∧
      20 * budget a lam ≤ 2 ^ lam := by
  have W0 : 0 < budget a lam := by unfold budget; positivity
  have e1 := (le_log_iff_exp_le (by positivity)).1 hh
  rw [le_div_iff₀ (by positivity)] at e1
  have e2 : 1 ≤ exp (h + 1) := one_le_exp (by linarith)
  have e3 := Nat.ceil_lt_add_one (show 0 ≤ 2 * exp (h + 1) by positivity)
  have p : (0 : ℝ) < 2 ^ lam := by positivity
  have e4 : 20 * budget a lam ≤ 2 ^ lam := by
    unfold budget; rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  have e5 : exp (h + 1) ≤ budget a lam := by nlinarith
  refine ⟨by nlinarith, e5, ?_, e4⟩
  have : exp (h + 1) ≤ exp (lam * log 2) := by
    rw [mul_comm, ← rpow_def_of_pos two_pos]; linarith
  have := exp_le_exp.1 this
  nlinarith [log_two_lt_d9]

lemma level_clash {lam a h T adv : ℝ} (l1 : 1 ≤ lam) (a0 : 0 < a) (h0 : 0 ≤ h) (hh : h + 1 ≤ lam)
    (hT : T ≤ 5 * budget a lam) (h1 : 0.3 * (a / (h + 1)) ≤ adv) (h2 : adv ≤ T * 2 ^ (-lam)) : False := by
  have p : (0 : ℝ) < 2 ^ lam := by positivity
  have e1 : a / lam ≤ a / (h + 1) := div_le_div_of_nonneg_left a0.le (by linarith) hh
  have e2 : T * 2 ^ (-lam) ≤ 5 * budget a lam * 2 ^ (-lam) := mul_le_mul_of_nonneg_right hT (by positivity)
  have e3 : 5 * budget a lam * 2 ^ (-lam) = 0.25 * (a / lam) := by
    rw [budget, rpow_neg (by norm_num)]; field_simp; ring
  have : 0 < a / lam := by positivity
  linarith

/-- ln (budget / z) ≥ s - (m + 2) u when z ≤ lam ^ m. -/
lemma log_budget {lam a z : ℝ} {m : ℕ} (l1 : 100 ≤ lam) (a0 : 1 / 2 ≤ a) (z0 : 0 < z) (hz : z ≤ lam ^ m) :
    lam * log 2 - (m + 2) * log lam ≤ log (budget a lam / z) := by
  have p : (0 : ℝ) < 2 ^ lam := by positivity
  have e : (2 : ℝ) ^ lam / lam ^ (m + 2) ≤ budget a lam / z := by
    rw [budget, div_div, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : lam * z ≤ lam * lam ^ m := mul_le_mul_of_nonneg_left hz (by linarith)
    have a2 : 1 ≤ 0.05 * a * lam := by nlinarith
    have a3 := mul_le_mul a2 a1 (by positivity) (by positivity)
    have a4 := mul_le_mul_of_nonneg_left a3 p.le
    nlinarith
  have := log_le_log (by positivity) e
  rw [log_div (by positivity) (by positivity), log_rpow two_pos, log_pow] at this
  push_cast at this; exact this

/-- Adding over J scales with steps ρ. -/
lemma sum_scales {η s X x D ρ E A B lb : ℝ} {J : ℕ} (η0 : 0 < η) (η1 : η ≤ 1 / 20) (s1 : 1 ≤ s)
    (Xs : X ≤ s) (x1 : x ≤ X) (x2 : (1 - η) * X ≤ x) (D1 : D ≤ η * X) (D2 : D ≤ η ^ 2 * s / 100)
    (hA : s - D ≤ A) (hB : (1 - 3 * η) * s ≤ B) (ρ0 : 0 < ρ) (hJ : 1 ≤ J) (J1 : (J - 1) * ρ ≤ x)
    (J2 : x - D ≤ J * ρ) (E0 : 0 < E) (E1 : E ≤ D)
    (hs : B * ∑ j ∈ range J, (A - j * ρ) ≤ (lb + 3 + 2 * J) * E) :
    s ^ 2 / 5 ≤ lb * E ∧ ∀ lq, ρ ≤ (1 + η) * lq → (1 - 8 * η) * s * X * (s - X / 2) ≤ lb * E * lq := by
  have J0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have X0 : 0 < X := by nlinarith only [E0, E1, D1, η0]
  have sm : ∑ j ∈ range J, (A - j * ρ) = J * (A - (J - 1) * ρ / 2) := by
    clear hJ J1 J2 hs J0
    induction J with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  set Z := (1 - η) * (s - X / 2) with hZ
  have ηs : 0 < η * s := by positivity
  have Ds : D ≤ η * s / 2000 := by nlinarith only [D2, ηs, η1]
  have ηX : η * X ≤ η * s := mul_le_mul_of_nonneg_left Xs η0.le
  have η2 : η * s ≤ s / 20 := by nlinarith only [η1, s1]
  have Z1 : Z ≤ A - (J - 1) * ρ / 2 := by rw [hZ]; linarith
  have Z2 : 0.4 * s ≤ Z := by
    have : 0 ≤ η * X := by positivity
    rw [hZ]; linarith
  have B1 : 0.8 * s ≤ B := by linarith
  have BZ : 0.32 * s ^ 2 ≤ B * Z := by
    have := mul_le_mul B1 Z2 (by linarith) (by linarith)
    linarith
  have e1 : B * (J * Z) ≤ (lb + 3 + 2 * J) * E := by
    rw [sm] at hs
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Z1 (by linarith)) (by linarith)) hs
  clear_value Z
  have e2 : 5 * D ≤ η * (B * Z) := by
    have a := mul_le_mul_of_nonneg_left BZ η0.le
    have b := mul_le_mul_of_nonneg_left s1 ηs.le
    linarith
  have e3 : (3 + 2 * J) * E ≤ J * (η * (B * Z)) := by
    have a := mul_le_mul_of_nonneg_left (show 5 * E ≤ η * (B * Z) by linarith) (show (0 : ℝ) ≤ J by linarith)
    have b := mul_le_mul_of_nonneg_right J0 E0.le
    linarith
  have e4 : (1 - η) * (B * Z) * J ≤ lb * E := by linarith
  have s2 : 0 < s ^ 2 := by positivity
  have BZ1 : 0.95 * (0.32 * s ^ 2) ≤ (1 - η) * (B * Z) := mul_le_mul (by linarith) BZ (by linarith) (by linarith)
  have BZ0 : 0 < (1 - η) * (B * Z) := by linarith
  have e5 : (1 - η) * (B * Z) ≤ lb * E := le_trans (le_mul_of_one_le_right BZ0.le J0) e4
  refine ⟨by linarith, fun lq hq => ?_⟩
  have e6 : (1 - η) * (B * Z) * ((1 - 2 * η) * X) ≤ lb * E * ((1 + η) * lq) := by
    have a := mul_le_mul_of_nonneg_left (show (1 - 2 * η) * X ≤ J * ρ by linarith) BZ0.le
    have b := mul_le_mul e4 hq ρ0.le (by linarith)
    linarith
  have P0 : 0 < s * X * (s - X / 2) := mul_pos (by positivity) (by linarith)
  have e7 : (1 - η) * ((1 - 3 * η) * s * Z) * ((1 - 2 * η) * X) ≤ (1 - η) * (B * Z) * ((1 - 2 * η) * X) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (by linarith))
      (by linarith)) (mul_nonneg (by linarith) X0.le)
  have e8 : (1 - 8 * η) * (1 + η) ≤ (1 - η) * (1 - 3 * η) * (1 - η) * (1 - 2 * η) := by
    nlinarith only [mul_pos η0 η0, mul_pos η0 (mul_pos η0 η0), sq_nonneg (η ^ 2), η1]
  have e9 := mul_le_mul_of_nonneg_right e8 P0.le
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + η by linarith)
  have := e7.trans e6
  rw [hZ] at this
  linarith
end PlainSigFloors
