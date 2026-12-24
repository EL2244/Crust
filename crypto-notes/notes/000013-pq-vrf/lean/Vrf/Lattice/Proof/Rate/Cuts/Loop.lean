import Vrf.Math.Expect
import Common.Tools.GaussTail
import Common.Tools.GaussMass
/-! # Weighted sums of Gaussian tails, by a recurrence in fixed point -/
noncomputable section
namespace Vrf.Lattice.Rate.CutSums
open Common Common.Gauss Vrf.Math Finset Real

/-- The chance of a value from n on, at variance v. -/
def X (v : ℕ) (n : ℤ) : ℝ := ex (gauss √v) fun a => I (n ≤ a)
/-- The chance of a size from n on. -/
def Y (v : ℕ) (n : ℤ) : ℝ := ex (gauss √v) fun a => I (n ≤ |a|)
def w (v : ℕ) (k : ℝ) : ℝ := exp (-k / (2 * v))
variable {v : ℕ}
theorem root_ne (h : 0 < v) : √(v : ℝ) ≠ 0 := by positivity
theorem X_nonneg (n : ℤ) : 0 ≤ X v n := ex_nonneg _ fun _ => I_nonneg _
theorem X_anti {m n : ℤ} (h : m ≤ n) : X v n ≤ X v m := ex_mono _ (.ind _) (.ind _) fun _ _ => I_mono h.trans
theorem X_neg (h : 0 < v) (n : ℤ) : (ex (gauss √v) fun a => I (n ≤ -a)) = X v n := by
  rw [X, ← ex_map _ (fun a : ℤ => -a) (f := fun a => I (n ≤ a)) (.ind _), gauss_map_neg (root_ne h), neg_zero]
theorem X_le_Y (n : ℤ) : X v n ≤ Y v n := ex_mono _ (.ind _) (.ind _) fun a _ => I_mono fun h => h.trans (le_abs_self a)
theorem Y_anti {m n : ℤ} (h : m ≤ n) : Y v n ≤ Y v m := ex_mono _ (.ind _) (.ind _) fun _ _ => I_mono h.trans
theorem Y_le (h : 0 < v) (n : ℕ) : Y v n ≤ 2 * w v (n ^ 2) := by
  have := tail_abs (root_ne h) (Nat.cast_nonneg n)
  rw [sq_sqrt (Nat.cast_nonneg v), mean_ind] at this
  rw [Y, ← chance_eq, Bounds.chance]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold w; positivity) (le_of_eq_of_le ?_ this)
  congr 1; ext a; simp only [Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl
theorem X_step (h : 0 < v) {z : ℝ} (z0 : 0 < z) (hz : 1 ≤ z ^ 2 * (2 * π * v)) (n : ℤ) : X v n ≤ X v (n + 1) + z * w v (n ^ 2) := by
  have s : 0 < √(v : ℝ) := by positivity
  have e : X v n = X v (n + 1) + (gauss √v 0 n).toReal := by
    have : (gauss √v 0 n).toReal = ex (gauss √v) fun a => I (a = n) := by
      rw [← chance_eq, Bounds.chance, ← mean_ind, mean_ind_eq]
    rw [this, X, X, ← ex_add _ (.ind _) (.ind _)]
    refine ex_congr _ fun a _ => ?_
    simp only [I_def]; split_ifs <;> first | omega | simp
  have t : 1 ≤ z * theta √v 0 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_theta_zero s) z0.le)
    rw [← sqrt_mul (Nat.cast_nonneg v), ← sqrt_sq z0.le, ← sqrt_mul (sq_nonneg z), one_le_sqrt]; linarith
  have p := theta_pos s 0
  rw [e, gauss_apply s.ne', ENNReal.toReal_ofReal (div_pos (rho_pos _ _) p).le, add_le_add_iff_left, div_le_iff₀ p, rho,
    sq_sqrt (Nat.cast_nonneg v), sub_zero, w]
  nlinarith [exp_pos (-(n : ℝ) ^ 2 / (2 * v))]

/-! ## The recurrence -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.casesOn n (k 0) fun m => k m.succ
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl
/-- A product on the scale 2^96, rounded up. -/
def up (a b : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.mul a b) 96)
/-- a is at least 2^96·x. -/
def Over (a : ℕ) (x : ℝ) : Prop := x * 2 ^ 96 ≤ a
theorem Over.up {a b : ℕ} {x y : ℝ} (ha : Over a (w v x)) (hb : Over b (w v y)) {t : ℝ} (e : t = x + y) : Over (up a b) (w v t) := by
  have m : w v t = w v x * w v y := by rw [w, w, w, ← exp_add, e]; congr 1; ring
  have l : a * b < 2 ^ 96 * CutSums.up a b := by
    show a * b < 2 ^ 96 * ((a * b) >>> 96 + 1); rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_mul_div_succ _ (by positivity)
  have l' : (a * b : ℝ) ≤ 2 ^ 96 * CutSums.up a b := by exact_mod_cast l.le
  have := mul_le_mul ha hb (by unfold w; positivity) (Nat.cast_nonneg a)
  unfold Over; rw [m]; nlinarith
/-- Four terms a block. -/
def loop (lo wt : ℕ → ℕ) (q : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool) (n : ℕ) : (r g h L C S : ℕ) → Bool :=
  n.rec (fun _ g _ L C S => k g L C S) fun _ ih r g h L C S =>
    force (up g h) fun g1 => force (up h q) fun h1 => force (up g1 h1) fun g2 => force (up h1 q) fun h2 =>
    force (up g2 h2) fun g3 => force (up h2 q) fun h3 => force (up g3 h3) fun g4 => force (up h3 q) fun h4 =>
    force (L + lo r) fun L => force (C + wt r) fun C => force (S + C * (g + g1 + g2 + g3)) fun S => force (r + 1) fun r =>
    ih r g4 h4 L C S
/-- The sum that the loop bounds. -/
def total (v : ℕ) (lo wt : ℕ → ℕ) (R : ℕ) : ℝ := ∑ r ∈ range R, (lo r + wt r * X v (4 * r + 1))
theorem loop_succ (lo wt : ℕ → ℕ) (q : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool) (n r g h L C S : ℕ) : loop lo wt q k (n + 1) r g h L C S =
    loop lo wt q k n (r + 1) (up (up (up (up g h) (up h q)) (up (up h q) q)) (up (up (up h q) q) q)) (up (up (up (up h q) q) q) q)
      (L + lo r) (C + wt r) (S + (C + wt r) * (g + up g h + up (up g h) (up h q) + up (up (up g h) (up h q)) (up (up h q) q))) := by
  simp only [loop, force_eq]
theorem loop_spec (hv : 0 < v) {z : ℝ} (z0 : 0 < z) (hz : 1 ≤ z ^ 2 * (2 * π * v)) {lo wt : ℕ → ℕ} {q : ℕ} (hq : Over q (w v 2))
    {k : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ (n r g h L C S : ℕ), Over g (w v ((4 * r + 1) ^ 2)) → Over h (w v (8 * r + 3)) →
    total v lo wt r ≤ L + S * z / 2 ^ 96 + C * X v (4 * r + 1) → loop lo wt q k n r g h L C S = true →
    ∃ g L C S, k g L C S = true ∧ Over g (w v ((4 * (r + n : ℕ) + 1) ^ 2)) ∧
      total v lo wt (r + n) ≤ L + S * z / 2 ^ 96 + C * X v (4 * (r + n : ℕ) + 1)
  | 0, r, g, h, L, C, S, hg, _, t, e => ⟨g, L, C, S, e, hg, t⟩
  | n + 1, r, g, h, L, C, S, hg, hh, t, e => by
    rw [loop_succ] at e
    have g1 := hg.up hh (t := (4 * r + 2) ^ 2) (by ring)
    have h1 := hh.up hq (t := 8 * r + 5) (by ring)
    have g2 := g1.up h1 (t := (4 * r + 3) ^ 2) (by ring)
    have h2 := h1.up hq (t := 8 * r + 7) (by ring)
    have g3 := g2.up h2 (t := (4 * r + 4) ^ 2) (by ring)
    have h3 := h2.up hq (t := 8 * r + 9) (by ring)
    have g4 := g3.up h3 (t := (4 * (r + 1 : ℕ) + 1) ^ 2) (by push_cast; ring)
    have h4 := h3.up hq (t := 8 * (r + 1 : ℕ) + 3) (by push_cast; ring)
    rw [show r + (n + 1) = r + 1 + n by omega]
    refine loop_spec hv z0 hz hq n (r + 1) _ _ _ _ _ g4 h4 ?_ e
    have s1 := X_step hv z0 hz (4 * r + 1)
    have s2 := X_step hv z0 hz (4 * r + 2)
    have s3 := X_step hv z0 hz (4 * r + 3)
    have s4 := X_step hv z0 hz (4 * r + 4)
    simp only [add_assoc] at s1 s2 s3 s4
    norm_num at s1 s2 s3 s4
    unfold Over at hg g1 g2 g3
    generalize up (up (up g h) (up h q)) (up (up h q) q) = c3 at *
    generalize up (up g h) (up h q) = c2 at *
    generalize up g h = c1 at *
    have s : X v (4 * r + 1) ≤ X v (4 * r + 5) + (g + c1 + c2 + c3) * z / 2 ^ 96 := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hg z0.le, mul_le_mul_of_nonneg_left g1 z0.le, mul_le_mul_of_nonneg_left g2 z0.le,
        mul_le_mul_of_nonneg_left g3 z0.le]
    have := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ C + wt r by positivity)
    rw [total, sum_range_succ, ← total, show (4 * (r + 1 : ℕ) + 1 : ℤ) = 4 * r + 5 by push_cast; ring]
    push_cast
    linear_combination t + this
/-- exp(-k/2v) from above. -/
def first (v k : ℕ) : ℕ := 2 ^ 96 * (8 * v ^ 2) / (8 * v ^ 2 + 4 * v * k + k ^ 2) + 1
theorem over_first (hv : 0 < v) (k : ℕ) : Over (first v k) (w v k) := by
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  have l := Nat.lt_mul_div_succ (2 ^ 96 * (8 * v ^ 2)) (show 0 < 8 * v ^ 2 + 4 * v * k + k ^ 2 by positivity)
  have l' : (2 ^ 96 * (8 * v ^ 2) : ℝ) ≤ (8 * v ^ 2 + 4 * v * k + k ^ 2) * first v k := by exact_mod_cast l.le
  have e := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ k / (2 * v) by positivity)
  have e' : 8 * (v : ℝ) ^ 2 + 4 * v * k + k ^ 2 ≤ 8 * v ^ 2 * exp (k / (2 * v)) :=
    le_of_eq_of_le (by field_simp; ring) (mul_le_mul_of_nonneg_left e (show (0 : ℝ) ≤ 8 * v ^ 2 by positivity))
  rw [Over, w, neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  have := mul_le_mul_of_nonneg_right e' (Nat.cast_nonneg (first v k))
  refine le_of_mul_le_mul_left (a := 8 * (v : ℝ) ^ 2) ?_ (by positivity)
  nlinarith
/-- The check: the sum is at most A, and the weight after R blocks is at most 2^-44. 1/√(2πv) is at most a/2^32. -/
def check (v a : ℕ) (lo wt : ℕ → ℕ) (R A : ℕ) : Bool :=
  Nat.ble (2 ^ 64 * 10 ^ 6) (a ^ 2 * 6283184 * v) && loop lo wt (first v 2)
    (fun g L C S => Nat.ble g (2 ^ 52) && Nat.ble (L * 2 ^ 128 + S * a + 2 ^ 33 * C * g) (A * 2 ^ 112)) R 0 (first v 1) (first v 3) 0 0 0
theorem of_check (hv : 0 < v) {a R A : ℕ} {lo wt : ℕ → ℕ} (h : check v a lo wt R A = true) :
    total v lo wt R ≤ A / 2 ^ 16 ∧ Y v (4 * R + 1) ≤ 1 / 2 ^ 43 := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨ha, h⟩ := h
  have a0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have ha' : (2 ^ 64 * 10 ^ 6 : ℝ) ≤ a ^ 2 * 6283184 * v := by exact_mod_cast ha
  have hz : (1 : ℝ) ≤ (a / 2 ^ 32) ^ 2 * (2 * π * v) := by
    have := mul_le_mul_of_nonneg_left pi_gt_d6.le (show (0 : ℝ) ≤ a ^ 2 * v by positivity)
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨g, L, C, S, e, hg, t⟩ := loop_spec hv (z := a / 2 ^ 32) (by positivity) hz (by simpa using over_first hv 2) R 0 _ _ 0 0 0
    (by simpa using over_first hv 1) (by simpa using over_first hv 3) (by simp [total]) h
  simp only [Bool.and_eq_true, Nat.ble_eq, zero_add] at e hg t
  have y := Y_le hv (4 * R + 1)
  push_cast at y
  have e1 : (g : ℝ) ≤ 2 ^ 52 := by exact_mod_cast e.1
  have e2 : (L * 2 ^ 128 + S * a + 2 ^ 33 * C * g : ℝ) ≤ A * 2 ^ 112 := by exact_mod_cast e.2
  unfold Over at hg
  have x : X v (4 * R + 1) ≤ 2 * g / 2 ^ 96 := by linarith [X_le_Y (v := v) (4 * R + 1)]
  have := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg C)
  exact ⟨by linarith, by linarith⟩
end Vrf.Lattice.Rate.CutSums
