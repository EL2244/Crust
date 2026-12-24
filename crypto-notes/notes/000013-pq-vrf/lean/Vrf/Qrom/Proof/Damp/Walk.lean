import Vrf.Qrom.Proof.Damp.Core
import Vrf.Qrom.Proof.Damp.Counts
/-! # The walk from one game to the other through the passes of the grid, on fixed tables -/
noncomputable section
namespace Vrf.Qrom.Damp
open Classical Common Matrix Quantum Quantum.Reset Quantum.Puncture Quantum.Phases
open Quantum.Textbook (M M_op M_shift pr pr_nonneg measure_keeps)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem sigma_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Weak.sigma s ≤ s := by
  have c := Real.cosh_pos s
  have a := Real.exp_bound (x := s) (by rwa [abs_of_nonneg h0]) (n := 4) (by norm_num)
  have b := Real.exp_bound (x := -s) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 4) (by norm_num)
  rw [abs_neg] at b; rw [abs_of_nonneg h0] at a b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a b
  norm_num at a b
  have a1 := (abs_le.1 a).2; have a2 := (abs_le.1 a).1; have b1 := (abs_le.1 b).1
  have s4 : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_nonneg h0 3]
  have s4' : s ^ 4 ≤ s ^ 2 := by nlinarith [pow_nonneg h0 2, mul_nonneg h0 h0]
  have sh : Real.sinh s ≤ s * (1 + 7 / 32 * s ^ 2) := by rw [Real.sinh_eq]; nlinarith
  have ch : (1 + 7 / 32 * s ^ 2) ^ 2 ≤ Real.cosh s := by
    refine le_trans ?_ (show 1 + s ^ 2 / 2 ≤ Real.cosh s from ?_)
    · nlinarith
    · have := Real.cosh_sq_sub_sinh_sq (s / 2)
      have e : Real.cosh s = Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 := by rw [← Real.cosh_two_mul]; ring_nf
      have : s / 2 ≤ Real.sinh (s / 2) := Real.self_le_sinh_iff.2 (by linarith)
      nlinarith
  rw [Weak.sigma, div_le_iff₀ (Real.sqrt_pos.2 c)]
  exact sh.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ch) h0)
theorem tanh_sq (y : ℝ) : Real.tanh y ^ 2 < 1 := by
  have := Weak.one_sub_tanh_sq y; have := Real.cosh_pos y
  have : 0 < 1 / Real.cosh y ^ 2 := by positivity
  linarith
theorem pass_odds (a : ℝ) : 1 - 2 * Real.sigmoid a = Real.tanh (-a / 2) := by
  have e : Real.exp (-a) = Real.exp (-a / 2) * Real.exp (-a / 2) := by rw [← Real.exp_add]; ring_nf
  have p := Real.exp_pos (-a / 2)
  rw [Real.sigmoid_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg (-a / 2), e]
  field_simp; ring
theorem steps {g b : ℕ → ℝ} (h : ∀ i, g i - g (i + 1) ≤ b i) {i j : ℕ} (ij : i ≤ j) : g i - g j ≤ ∑ k ∈ Finset.Ico i j, b k := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ j ij ih => rw [Finset.sum_Ico_succ_top ij]; linarith [h j]

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
variable (T : Tree S Q R α) (s : σ) (u : S.Basis → ℂ) (e : ε)
/-- The mass in A less the mass outside A, the finds in layers and the finds at classical calls. -/
def zed (A : Option β → Prop) (w : ℝ) : ℝ :=
  (run E val h fin w (Textbook.ind A) T s u e).toReal - (run E val h fin w (Textbook.ind (¬ A ·)) T s u e).toReal
def lost (w : ℝ) : ℝ≥0∞ := .ofReal (1 - w ^ 2) * wt E val h w T s u e
def held (w : ℝ) : ℝ≥0∞ := run E val h fin w stopped T s u e
variable {E val h T s u e} (X : ∀ y : S.V, y + y = 0) {c ok q d n} (hT : T.Caps c ok q d n) (hu : mass u = 1)
include X hT hu
theorem whole {w : ℝ} (hw : w ^ 2 ≤ 1) : run E val h fin w (fun _ => 1) T s u e + lost E val h T s u e w = 1 := by
  rw [lost, total E val h fin X hw hT, M, hu, ENNReal.ofReal_one]
theorem run_le {w : ℝ} (hw : w ^ 2 ≤ 1) {φ φ' : Option β → ℝ≥0∞} (hφ : ∀ y, φ y + φ' y = 1) : run E val h fin w φ T s u e ≤ 1 := by
  rw [← whole fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) hw, ← funext hφ, run_add]
  exact le_add_right le_self_add
theorem ind_ne {w : ℝ} (hw : w ^ 2 ≤ 1) (A : Option β → Prop) : run E val h fin w (Textbook.ind A) T s u e ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (run_le fin X hT hu hw (φ' := Textbook.ind (¬ A ·)) fun y => by
    by_cases a : A y <;> simp [Textbook.ind, a])
theorem held_ne {w : ℝ} (hw : w ^ 2 ≤ 1) : held E val h fin T s u e w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (run_le fin X hT hu hw (φ' := fun y => 1 - stopped y) fun y => by cases y <;> simp [stopped])
include fin in
theorem lost_ne {w : ℝ} (hw : w ^ 2 ≤ 1) : lost E val h T s u e w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((whole fin X hT hu hw) ▸ le_add_self)
theorem zed_le {w w' δ : ℝ} (hw : w ^ 2 ≤ 1) (hw' : w' ^ 2 ≤ 1) (hδ : 0 ≤ δ) (D : dd E val h w w' T s u u e ≤ .ofReal δ) (A) :
    zed E val h fin T s u e A w - zed E val h fin T s u e A w' ≤ 2 * √δ := by
  refine (le_of_all_t (u := 2) (v := δ / 2) zero_le_two (by positivity) fun t ht => ?_).trans_eq (by congr 2; ring)
  have one {w : ℝ} (hw : w ^ 2 ≤ 1) : run E val h fin w (fun _ => 1) T s u e ≤ .ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact run_le fin X hT hu hw (φ' := 0) fun _ => by simp
  have j := (joint E val h fin (w := w) (w' := w') ht A T s u u e).trans (add_le_add le_rfl (add_le_add (mul_le_mul_right D _)
    (mul_le_mul_right (add_le_add (one hw) (one hw')) _)))
  rw [← ENNReal.ofReal_toReal (ind_ne fin X hT hu hw A), ← ENNReal.ofReal_toReal (ind_ne fin X hT hu hw' A),
    ← ENNReal.ofReal_toReal (ind_ne fin X hT hu hw (¬ A ·)), ← ENNReal.ofReal_toReal (ind_ne fin X hT hu hw' (¬ A ·))] at j
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at j
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 j
  have e : 1 / (2 * t) * δ = δ / 2 / t := by field_simp
  unfold zed; linarith
/-- A cell of length t costs `zed` at most 2t times the root of the finds at its midpoint, on a path through the midpoint. -/
theorem cell (y : ℝ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (A A') :
    zed E val h fin T s u e A (Real.tanh (y + t / 2)) - zed E val h fin T s u e A (Real.tanh y) +
      (zed E val h fin T s u e A' (Real.tanh y) - zed E val h fin T s u e A' (Real.tanh (y - t / 2))) ≤
      2 * (t * √(lost E val h T s u e (Real.tanh y)).toReal) := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  have t0 : 0 < Real.tanh (t / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have a := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (tanh_sq y))
  have m := mid_inv E val h X a.1 a.2 t0 (Weak.tanh_lt_one_p _) hT s u u u e
  have p0 : pot (Real.tanh (t / 2)) u u u = 0 := by
    rw [pot, show (1 : ℂ) • u + (-1 : ℂ) • u + (0 : ℂ) • u = 0 by module, show (1 : ℂ) • u + (1 : ℂ) • u + (-2 : ℂ) • u = 0 by module]; simp
  have e2 : (Real.tanh y - Real.tanh (t / 2)) / (1 - Real.tanh y * Real.tanh (t / 2)) = Real.tanh (y - t / 2) := by
    rw [sub_eq_add_neg y, Weak.tanh_add', Real.tanh_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [p0, ENNReal.ofReal_zero, zero_add, ← Weak.sigma_sq, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, ← Weak.tanh_add', e2] at m
  change _ ≤ _ * lost E val h T s u e _ at m
  have ne := lost_ne fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) (tanh_sq y).le
  have top : ∀ {a b k : ℝ≥0∞}, 2 * (a + b) ≤ k → k ≠ ⊤ → a ≠ ⊤ ∧ b ≠ ⊤ := fun l k => by
    constructor <;> rintro rfl <;> simp_all
  obtain ⟨n1, n2⟩ := top m (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ne)
  have z1 := zed_le fin X hT hu (tanh_sq _).le (tanh_sq _).le ENNReal.toReal_nonneg (ENNReal.ofReal_toReal n1).ge A
  have z2 := zed_le fin X hT hu (tanh_sq _).le (tanh_sq _).le ENNReal.toReal_nonneg (ENNReal.ofReal_toReal n2).ge A'
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ne) m
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add n1 n2, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat] at r
  have sg := pow_le_pow_left₀ (Weak.sigma_nonneg h0.le) (sigma_le h0.le h1) 2
  generalize dd E val h (Real.tanh (y + t / 2)) (Real.tanh y) T s u u e = a, dd E val h (Real.tanh y) (Real.tanh (y - t / 2)) T s u u e = b,
    lost E val h T s u e (Real.tanh y) = f at *
  have : √a.toReal + √b.toReal ≤ t * √f.toReal := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    nlinarith [Real.sq_sqrt a.toReal_nonneg, Real.sq_sqrt b.toReal_nonneg, sq_nonneg (√a.toReal - √b.toReal),
      mul_le_mul_of_nonneg_right sg f.toReal_nonneg]
  linarith
theorem end_dd {η w : ℝ} (hη : η ^ 2 = 1) (hw : w ^ 2 < 1) (hd : d * (η - w) ^ 2 ≤ 1 - w ^ 2) (nl : lost E val h T s u e w ≠ ⊤) :
    dd E val h η w T s u u e ≤ .ofReal (lost E val h T s u e w).toReal := by
  have p : 0 < 1 - w ^ 2 := by linarith
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  set x : ℝ := δ * (1 - w ^ 2) / 4 with hx
  have i := end_inv E val h X (w := w) (D := x + d) hη (show 0 < x by positivity) hT le_rfl s u u e
  have l1 : (lost E val h T s u e w).toReal ≤ 1 := by
    have := whole (β := Unit) (fun _ _ => .ret ()) X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) hw.le
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one, ← this]; exact le_add_self)
  have k : (η - w) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (η + w)]
  rw [Weak.M_sub_self, mul_zero, zero_add] at i
  refine i.trans ?_
  calc _ ≤ ENNReal.ofReal ((1 + δ) * (1 - w ^ 2)) * wt E val h w T s u e := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        nlinarith [mul_le_mul_of_nonneg_left k (show 0 ≤ x by positivity)]
    _ = .ofReal ((1 + δ) * (lost E val h T s u e w).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal nl, mul_assoc]; rfl
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add ENNReal.toReal_nonneg δ.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [δ.coe_nonneg])
theorem ends (A) : zed E val h fin T s u e A 1 - zed E val h fin T s u e A (Real.tanh (Real.log d / 2)) ≤
      2 * √(lost E val h T s u e (Real.tanh (Real.log d / 2))).toReal ∧
    zed E val h fin T s u e A (Real.tanh (-(Real.log d / 2))) - zed E val h fin T s u e A (-1) ≤
      2 * √(lost E val h T s u e (Real.tanh (-(Real.log d / 2)))).toReal := by
  have q2 := tanh_sq (Real.log d / 2)
  have k : d * (1 - Real.tanh (Real.log d / 2)) ^ 2 ≤ 1 - Real.tanh (Real.log d / 2) ^ 2 := by
    have r := Weak.exp_ratio (Real.log d / 2)
    rw [div_eq_iff (by linarith)] at r
    rw [r, ← mul_assoc]
    refine mul_le_of_le_one_left (by linarith) ?_
    rcases d.eq_zero_or_pos with rfl | p
    · simp
    · rw [show 2 * (Real.log d / 2) = Real.log d by ring, Real.exp_neg, Real.exp_log (by positivity), mul_inv_cancel₀ (by positivity)]
  refine ⟨zed_le fin X hT hu (by norm_num) q2.le ENNReal.toReal_nonneg (end_dd X hT hu (by norm_num) q2 k (lost_ne fin X hT hu q2.le)) A,
    zed_le fin X hT hu (tanh_sq _).le (by norm_num) ENNReal.toReal_nonneg ?_ A⟩
  rw [dd_symm]
  exact end_dd X hT hu (by norm_num) (tanh_sq _) (by rw [Real.tanh_neg]; nlinarith) (lost_ne fin X hT hu (tanh_sq _).le)
/-- The walk passes through each point of the grid, where the stops change sides. -/
theorem walk {J : ℕ} (hJ : Real.log d ≤ J) (A A' : Option β → Prop) (j : Bool ⊕ Fin J) :
    zed E val h fin T s u e A 1 - zed E val h fin T s u e A' (-1) ≤
      2 * ((2 + Real.log d) * ∑ i, (grid d J i).toReal * √(lost E val h T s u e (Real.tanh (-odds d J i / 2))).toReal) +
      (zed E val h fin T s u e A (Real.tanh (-odds d J j / 2)) - zed E val h fin T s u e A' (Real.tanh (-odds d J j / 2))) := by
  have l := log_nonneg d
  set t := Real.log d / J with ht
  have t0 : 0 ≤ t := by positivity
  have tJ : J * t = Real.log d := cells hJ
  have t1 : t ≤ 1 := div_le_one_of_le₀ hJ J.cast_nonneg
  let b (i : ℕ) : ℝ := 2 * (t * √(lost E val h T s u e (Real.tanh (Real.log d / 2 - (i + 1 / 2) * t))).toReal)
  let g (A : Option β → Prop) (i : ℕ) := zed E val h fin T s u e A (Real.tanh (Real.log d / 2 - i * t))
  have one (i : ℕ) (A A') : g A i - zed E val h fin T s u e A (Real.tanh (Real.log d / 2 - (i + 1 / 2) * t)) +
      (zed E val h fin T s u e A' (Real.tanh (Real.log d / 2 - (i + 1 / 2) * t)) - g A' (i + 1)) ≤ b i := by
    have := cell fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) (Real.log d / 2 - (i + 1 / 2) * t) t0 t1 A A'
    rwa [show Real.log d / 2 - (i + 1 / 2) * t + t / 2 = Real.log d / 2 - i * t by ring,
      show Real.log d / 2 - (i + 1 / 2) * t - t / 2 = Real.log d / 2 - (i + 1 : ℕ) * t by push_cast; ring] at this
  have st (A) {i j : ℕ} (ij : i ≤ j) := steps (g := g A) (b := b) (fun i => by linarith [one i A A]) ij
  have o0 : -odds d J (.inl false) / 2 = Real.log d / 2 := by simp [odds]
  have o1 : -odds d J (.inl true) / 2 = -(Real.log d / 2) := by simp [odds, neg_div]
  have o2 (i : Fin J) : -odds d J (.inr i) / 2 = Real.log d / 2 - (i + 1 / 2) * t := by simp only [odds, ht]; ring
  have g0 (A) : g A 0 = zed E val h fin T s u e A (Real.tanh (Real.log d / 2)) := by simp [g]
  have gJ (A) : g A J = zed E val h fin T s u e A (Real.tanh (-(Real.log d / 2))) := by simp only [g, tJ]; congr 2; ring
  have sum : 2 * ((2 + Real.log d) * ∑ i, (grid d J i).toReal * √(lost E val h T s u e (Real.tanh (-odds d J i / 2))).toReal) =
      2 * √(lost E val h T s u e (Real.tanh (Real.log d / 2))).toReal +
      2 * √(lost E val h T s u e (Real.tanh (-(Real.log d / 2)))).toReal + ∑ i ∈ Finset.Ico 0 J, b i := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, ← Finset.range_eq_Ico, Finset.sum_range]
    simp only [(grid_holds d J hJ).1, (grid_holds d J hJ).2, o0, o1, o2, b, ← ht, ← Finset.mul_sum]
    field_simp; ring
  have e1 := (ends fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) A).1
  have e2 := (ends fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) A').2
  rw [sum]
  match j with
  | .inl false => have := st A' J.zero_le; rw [o0]; rw [g0, gJ] at this; linarith
  | .inl true => have := st A J.zero_le; rw [o1]; rw [g0, gJ] at this; linarith
  | .inr j =>
    have a := st A j.1.zero_le; have a' := st A' (show j.1 + 1 ≤ J from j.2); have m := one j A A'
    rw [o2, ← Finset.sum_Ico_consecutive b j.1.zero_le j.2.le, Finset.sum_eq_sum_Ico_succ_bot j.2]
    rw [g0] at a; rw [gJ] at a'; linarith
/-- The gap of the two games on tables, in a form that is linear in the finder's chances. -/
theorem table {J : ℕ} (hJ : Real.log d ≤ J) (P : β → Prop) {η : ℝ} (hη : 0 < η) :
    fm E val (T.serve (h false) fin s) (Textbook.ind P) u e ≤ fm E val (T.serve (h true) fin s) (Textbook.ind P) u e +
      ∑ j, grid d J j * (1 * held E val h fin T s u e (Real.tanh (-odds d J j / 2)) +
        .ofReal ((2 + Real.log d) / (2 * η)) * lost E val h T s u e (Real.tanh (-odds d J j / 2))) + .ofReal ((2 + Real.log d) / 2 * η) := by
  have l := log_nonneg d
  let A (b : Prop) (P : β → Prop) (y : Option β) : Prop := y.elim b P
  have cs (b : Bool) := caps_serve (ok' := fun _ => True) (h := h b) fin hT (fun _ _ _ => trivial) s
  have M1 : M u = 1 := by rw [M, hu, ENNReal.ofReal_one]
  have ne (b : Bool) (P) : fm E val (T.serve (h b) fin s) (Textbook.ind P) u e ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (M1 ▸ fm_le E val (cs b) (Textbook.ind_le _) u e)
  have both (b : Bool) : (fm E val (T.serve (h b) fin s) (Textbook.ind P) u e).toReal +
      (fm E val (T.serve (h b) fin s) (Textbook.ind (¬ P ·)) u e).toReal = 1 := by
    rw [← ENNReal.toReal_add (ne _ _) (ne _ _), ← fm_add, show (fun b => Textbook.ind P b + Textbook.ind (¬ P ·) b) = fun _ => 1 from
      funext fun y => by by_cases a : P y <;> simp [Textbook.ind, a], fm, form_const E val (cs b), hu]; simp
  have up (b : Bool) (B : Option β → Prop) (a : B none) := ENNReal.toReal_mono (ind_ne fin X hT hu (by cases b <;> simp) B)
    ((game_between E val h fin b B hT s u e).1 a)
  have down (b : Bool) (B : Option β → Prop) (a : ¬ B none) := ENNReal.toReal_mono (ne b _) ((game_between E val h fin b B hT s u e).2 a)
  have z0 : 2 * (fm E val (T.serve (h false) fin s) (Textbook.ind P) u e).toReal - 1 ≤ zed E val h fin T s u e (A True P) 1 :=
    le_trans (by simp only [A, Option.elim]; linarith [both false]) (sub_le_sub (up false (A True P) trivial) (down false (¬ A True P ·) (not_not.2 trivial)))
  have z1 : zed E val h fin T s u e (A False P) (-1) ≤ 2 * (fm E val (T.serve (h true) fin s) (Textbook.ind P) u e).toReal - 1 :=
    le_trans (sub_le_sub (down true (A False P) id) (up true (¬ A False P ·) id)) (by simp only [A, Option.elim]; linarith [both true])
  have sides (w : ℝ) (hw : w ^ 2 ≤ 1) : zed E val h fin T s u e (A True P) w - zed E val h fin T s u e (A False P) w =
      2 * (held E val h fin T s u e w).toReal := by
    have e1 : Textbook.ind (A True P) = fun y => Textbook.ind (A False P) y + stopped y :=
      funext fun y => by cases y; exacts [by simp [Textbook.ind, A, stopped], (add_zero _).symm]
    have e2 : Textbook.ind (¬ A False P ·) = fun y => Textbook.ind (¬ A True P ·) y + stopped y :=
      funext fun y => by cases y; exacts [by simp [Textbook.ind, A, stopped], (add_zero _).symm]
    rw [zed, zed, e1, e2, run_add, run_add, ← held, ENNReal.toReal_add (ind_ne fin X hT hu hw _) (held_ne fin X hT hu hw),
      ENNReal.toReal_add (ind_ne fin X hT hu hw _) (held_ne fin X hT hu hw)]; ring
  have w (j) := walk fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) hJ (A True P) (A False P) j
  simp only [sides _ (tanh_sq _).le] at w
  have one : ∑ j, (grid d J j).toReal = 1 := by rw [← tsum_fintype (L := .unconditional _), tsum_pmf_toReal]
  have nl (j) := lost_ne fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) (tanh_sq (-odds d J j / 2)).le
  have nh (j) := held_ne fin X hT hu (E := E) (val := val) (h := h) (s := s) (e := e) (tanh_sq (-odds d J j / 2)).le
  have avg := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (w j) (grid d J j).toReal_nonneg
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one, one_mul] at avg
  have root : ∑ j, (grid d J j).toReal * √(lost E val h T s u e (Real.tanh (-odds d J j / 2))).toReal ≤
      η / 2 + 1 / (2 * η) * ∑ j, (grid d J j).toReal * (lost E val h T s u e (Real.tanh (-odds d J j / 2))).toReal := by
    rw [show η / 2 = ∑ j, (grid d J j).toReal * (η / 2) by rw [← Finset.sum_mul, one, one_mul], Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    generalize lost E val h T s u e _ = f
    rw [← Real.sq_sqrt f.toReal_nonneg, Real.sqrt_sq (Real.sqrt_nonneg _), ← sub_nonneg,
      show η / 2 + 1 / (2 * η) * √f.toReal ^ 2 - √f.toReal = (η - √f.toReal) ^ 2 / (2 * η) by field_simp; ring]
    positivity
  have nt (j) : grid d J j * (1 * held E val h fin T s u e (Real.tanh (-odds d J j / 2)) +
      .ofReal ((2 + Real.log d) / (2 * η)) * lost E val h T s u e (Real.tanh (-odds d J j / 2))) ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨by simpa using nh j, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (nl j)⟩)
  have ns := ENNReal.sum_ne_top.2 fun j (_ : j ∈ Finset.univ) => nt j
  refine (ENNReal.toReal_le_toReal (ne _ _) (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ne _ _, ns⟩, ENNReal.ofReal_ne_top⟩)).1 ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ne _ _, ns⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add (ne _ _) ns,
    ENNReal.toReal_sum fun j _ => nt j, ENNReal.toReal_ofReal (by positivity)]
  simp only [one_mul, ENNReal.toReal_mul, ENNReal.toReal_add (nh _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (nl _)),
    ENNReal.toReal_ofReal (show 0 ≤ (2 + Real.log d) / (2 * η) by positivity)]
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (grid d J _).toReal, ← Finset.mul_sum] at avg ⊢
  have := mul_le_mul_of_nonneg_left root (show 0 ≤ 2 + Real.log d by positivity)
  rw [div_eq_mul_one_div (2 + Real.log d) (2 * η)]
  nlinarith
end Vrf.Qrom.Damp
