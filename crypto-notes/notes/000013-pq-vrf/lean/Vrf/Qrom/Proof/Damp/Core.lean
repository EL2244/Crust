import Vrf.Qrom.Proof.Damp.Base
/-! # Distances of runs at different passes, on fixed tables

With answers added by XOR, a layer at the pass w keeps the even part and scales the odd part by w, and the two parts are
orthogonal. So the inductions of Quantum.Weak (PairsLast, SharpCore) carry over, for passes of both signs. -/
noncomputable section
namespace Vrf.Qrom.Damp
open Classical Common Matrix Quantum Quantum.Reset Quantum.Puncture Quantum.Phases
open Quantum.Textbook (M M_op M_shift pr pr_nonneg measure_keeps)
open scoped ENNReal
variable {Q G α β σ ε : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

section
variable {l : Finset (Fin S.K)} {v : Bool → S.X → S.V}
theorem swap_shift (X : ∀ y : S.V, y + y = 0) (b : Bool) (ψ : S.Basis → ℂ) :
    shift l (fun x => v false x + v true x) (shift l (v b) ψ) = shift l (v (!b)) ψ := by
  funext z
  refine congrArg ψ (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  by_cases hi : i ∈ l
  · simp only [if_pos hi, sub_sub]
    congr 1
    cases b
    · rw [add_right_comm, X, zero_add]; rfl
    · rw [add_assoc, X, add_zero]; rfl
  · simp only [if_neg hi]
theorem mass_parts {x y : S.Basis → ℂ} (hx : shift l (fun x => v false x + v true x) x = x)
    (hy : shift l (fun x => v false x + v true x) y = -y) : mass (x + y) = mass x + mass y := by
  have a := mass_shift l (fun x => v false x + v true x) (x + y)
  rw [shift_add, hx, hy, ← sub_eq_add_neg] at a
  linarith [mass_parallelogram x y]
theorem swap_ev (X : ∀ y : S.V, y + y = 0) (ψ) : shift l (fun x => v false x + v true x) (ev l v ψ) = ev l v ψ := by
  rw [ev, shift_smul, shift_add, swap_shift X, swap_shift X, add_comm]; rfl
theorem swap_od (X : ∀ y : S.V, y + y = 0) (ψ) : shift l (fun x => v false x + v true x) (od l v ψ) = -od l v ψ := by
  rw [od, shift_smul, shift_sub, swap_shift X, swap_shift X, ← smul_neg, neg_sub]; rfl
theorem mass_ev_od (ψ) : mass (ev l v ψ) + mass (od l v ψ) = mass ψ := by
  have := mass_parallelogram (shift l (v false) ψ) (shift l (v true) ψ)
  rw [ev, od, mass_smul, mass_smul]; simp only [mass_shift] at this
  norm_num; linarith
/-- A combination of three passes, and the same combination of the vectors before the layer. -/
theorem mass_comb (X : ∀ y : S.V, y + y = 0) (a b c : ℂ) (w w' w'' : ℝ) (x y z : S.Basis → ℂ) :
    mass (a • pass l v w x + b • pass l v w' y + c • pass l v w'' z) + mass (a • od l v x + b • od l v y + c • od l v z) =
      mass (a • x + b • y + c • z) + mass ((a * w) • od l v x + (b * w') • od l v y + (c * w'') • od l v z) := by
  have e : a • pass l v w x + b • pass l v w' y + c • pass l v w'' z = ev l v (a • x + b • y + c • z) +
      ((a * w) • od l v x + (b * w') • od l v y + (c * w'') • od l v z) := by
    simp only [pass, ev, shift_add, shift_smul]; module
  have o : od l v (a • x + b • y + c • z) = a • od l v x + b • od l v y + c • od l v z := by
    simp only [od, shift_add, shift_smul]; module
  rw [e, mass_parts (swap_ev X _) (by simp only [shift_add, shift_smul, swap_od X]; module), ← mass_ev_od (l := l) (v := v)
    (a • x + b • y + c • z), o]
  ring
theorem mass_pass (X : ∀ y : S.V, y + y = 0) (w : ℝ) (x : S.Basis → ℂ) :
    mass (pass l v w x) + (1 - w ^ 2) * mass (od l v x) = mass x := by
  have := mass_comb (l := l) (v := v) X 1 0 0 w w w x x x
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  linarith
/-- As Quantum.Weak.mid_real, for a pass of either sign. -/
theorem mid_real {a t : ℝ} (ha : -1 < a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t < 1) (p m o : ℝ) :
    ((a + t) / (1 + a * t) * p - (a - t) / (1 - a * t) * m) ^ 2 +
      1 / t ^ 2 * ((a + t) / (1 + a * t) * p + (a - t) / (1 - a * t) * m - 2 * (a * o)) ^ 2 ≤
    (p - m) ^ 2 + 1 / t ^ 2 * (p + m - 2 * o) ^ 2 + 4 * t ^ 2 / (1 - t ^ 4) * (1 - a ^ 2) * o ^ 2 := by
  have h1 : 0 < 1 + a * t := by nlinarith
  have h2 : 0 < 1 - a * t := by nlinarith
  have h3 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.le ht1 (by norm_num))
  have h4 : 0 < 1 - a ^ 2 := by nlinarith
  have : 0 ≤ (1 - a ^ 2) * ((1 - t ^ 4) / t ^ 2) * (p / (1 + a * t) + m / (1 - a * t) - 2 * o / (1 - t ^ 4)) ^ 2 := by positivity
  refine le_of_sub_nonneg (this.trans_eq ?_)
  field_simp; ring
/-- The potential of the ends u, u' and the midpoint o of a step. -/
def pot (t : ℝ) (u u' o : S.Basis → ℂ) : ℝ :=
  mass ((1 : ℂ) • u + (-1 : ℂ) • u' + (0 : ℂ) • o) + 1 / t ^ 2 * mass ((1 : ℂ) • u + (1 : ℂ) • u' + (-2 : ℂ) • o)
theorem pot_nonneg (t : ℝ) (u u' o : S.Basis → ℂ) : 0 ≤ pot t u u' o :=
  add_nonneg (mass_nonneg _) (mul_nonneg (by positivity) (mass_nonneg _))
theorem step_mid (X : ∀ y : S.V, y + y = 0) {a t : ℝ} (ha : -1 < a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t < 1) (u u' o : S.Basis → ℂ) :
    pot t (pass l v ((a + t) / (1 + a * t)) u) (pass l v ((a - t) / (1 - a * t)) u') (pass l v a o) ≤
      pot t u u' o + 4 * t ^ 2 / (1 - t ^ 4) * (1 - a ^ 2) * mass (od l v o) := by
  have c1 := mass_comb (l := l) (v := v) X 1 (-1) 0 ((a + t) / (1 + a * t)) ((a - t) / (1 - a * t)) a u u' o
  have c2 := mass_comb (l := l) (v := v) X 1 1 (-2) ((a + t) / (1 + a * t)) ((a - t) / (1 - a * t)) a u u' o
  have key := fun (p m o : ℝ) => mid_real ha ha1 ht ht1 p m o
  unfold pot
  generalize (a + t) / (1 + a * t) = w at *
  generalize (a - t) / (1 - a * t) = w' at *
  generalize od l v u = x at *; generalize od l v u' = y at *; generalize od l v o = z at *
  have : mass ((1 * w : ℂ) • x + (-1 * w' : ℂ) • y + (0 * a : ℂ) • z) + 1 / t ^ 2 * mass ((1 * w : ℂ) • x + (1 * w' : ℂ) • y + (-2 * a : ℂ) • z) ≤
      mass ((1 : ℂ) • x + (-1 : ℂ) • y + (0 : ℂ) • z) + 1 / t ^ 2 * mass ((1 : ℂ) • x + (1 : ℂ) • y + (-2 : ℂ) • z) +
        4 * t ^ 2 / (1 - t ^ 4) * (1 - a ^ 2) * mass z := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have r := key (x i).re (y i).re (z i).re
    have m := key (x i).im (y i).im (z i).im
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    linarith
  have c3 := congrArg (1 / t ^ 2 * ·) c2
  simp only [mul_add] at c3
  linarith
theorem leaf_mid {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (u u' o : S.Basis → ℂ) : 2 * (mass (u - o) + mass (o - u')) ≤ pot t u u' o := by
  have p := mass_parallelogram (u - o) (o - u')
  have e1 : (1 : ℂ) • u + (-1 : ℂ) • u' + (0 : ℂ) • o = u - o + (o - u') := by module
  have e2 : (1 : ℂ) • u + (1 : ℂ) • u' + (-2 : ℂ) • o = u - o - (o - u') := by module
  have : 1 ≤ 1 / t ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [pot, e1, e2]; nlinarith [mass_nonneg (u - o - (o - u'))]
theorem pot_op {m} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (t u u' o) :
    ∑ i, pot t (op i *ᵥ u) (op i *ᵥ u') (op i *ᵥ o) = pot t u u' o := by
  simp only [pot, ← mulVec_smul, ← mulVec_add, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mass_op h]
theorem step_end (X : ∀ y : S.V, y + y = 0) {η w x : ℝ} (hη : η ^ 2 = 1) (hx : 0 < x) (u u' : S.Basis → ℂ) :
    mass (pass l v η u - pass l v w u') ≤ (1 + 1 / x) * mass (u - u') + (1 + x) * ((η - w) ^ 2 * mass (od l v u')) := by
  have e : pass l v η u - pass l v w u' = pass l v η (u - u') + ((η - w : ℝ) : ℂ) • od l v u' := by
    simp only [pass, ev, od, shift_sub]; push_cast; module
  have a := mass_pass (l := l) (v := v) X η (u - u')
  have b := mass_add_le (pass l v η (u - u')) (((η - w : ℝ) : ℂ) • od l v u') (one_div_pos.2 hx)
  rw [hη, sub_self, zero_mul, add_zero] at a
  rwa [one_div_one_div, a, mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← e] at b
end

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
variable (h : Bool → (x : Q) → σ → Prog G RG (R x × σ)) (fin : α → σ → Prog G RG β)
/-- The squared distance of the runs at two passes, over their leaves. -/
def dd (w w' : ℝ) : Tree S Q R α → σ → (S.Basis → ℂ) → (S.Basis → ℂ) → ε → ℝ≥0∞
  | .ret _, _, u, v, _ => M (u - v)
  | .draw p k, s, u, v, e => ∑' b, p b * dd w w' (k b) s u v e
  | .ask x k, s, u, v, e => if differ E h x s e then M (u - v) else
      ∑' r, lawWith E (h false x s) e r * dd w w' (k r.1.1) r.1.2 u v r.2
  | .act _ op k, s, u, v, e => ∑ o, dd w w' (k o) s (op o *ᵥ u) (op o *ᵥ v) e
  | .layer l f k, s, u, v, e => dd w w' k s (pass l (both val h f s e) w u) (pass l (both val h f s e) w' v) e
variable (X : ∀ y : S.V, y + y = 0) {T : Tree S Q R α} {c ok q d n}
include X
theorem total {w : ℝ} (hw : w ^ 2 ≤ 1) (hT : T.Caps c ok q d n) (s u e) :
    run E val h fin w (fun _ => 1) T s u e + .ofReal (1 - w ^ 2) * wt E val h w T s u e = M u := by
  induction T generalizing s u e q d n with
  | ret x => simp [run, wt, psum_const]
  | draw p k ih =>
    rw [run, wt, ← wsum_mul, ← wsum_add, ← psum_const p (M u)]; exact tsum_support_congr p fun b hb => ih b (hT b hb) s u e
  | ask x k ih =>
    rw [run, wt]; split_ifs
    · simp
    · rw [← wsum_mul, ← wsum_add, ← psum_const (lawWith E (h false x s) e) (M u)]
      exact tsum_congr fun r => congrArg _ (ih _ (hT.2 _) _ _ _)
  | act m op k ih =>
    rw [run, wt, Finset.mul_sum, ← Finset.sum_add_distrib, ← M_op hT.1 u]; exact Finset.sum_congr rfl fun i _ => ih i (hT.2 i) _ _ _
  | layer l f k ih =>
    rw [run, wt, mul_add, add_comm (_ * M _), ← add_assoc, ih hT.2.2.2, M, M, M, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (mass_nonneg _) (mul_nonneg (by linarith) (mass_nonneg _)), mass_pass X]
theorem mid_inv {a t : ℝ} (ha : -1 < a) (ha1 : a < 1) (ht : 0 < t) (ht1 : t < 1) (hT : T.Caps c ok q d n) (s u v o e) :
    2 * (dd E val h ((a + t) / (1 + a * t)) a T s u o e + dd E val h a ((a - t) / (1 - a * t)) T s o v e) ≤
      .ofReal (pot t u v o) + .ofReal (4 * t ^ 2 / (1 - t ^ 4) * (1 - a ^ 2)) * wt E val h a T s o e := by
  have h3 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.le ht1 (by norm_num))
  have h4 : 0 < 1 - a ^ 2 := by nlinarith
  have leaf (u v o : S.Basis → ℂ) : 2 * (M (u - o) + M (o - v)) ≤ .ofReal (pot t u v o) := by
    rw [M, M, ← ENNReal.ofReal_add (mass_nonneg _) (mass_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (leaf_mid ht ht1 u v o)
  induction T generalizing s u v o e q d n with
  | ret x => exact le_add_right (leaf u v o)
  | draw p k ih =>
    rw [dd, dd, wt, ← wsum_mul, ← psum_const p (.ofReal (pot t u v o)), ← wsum_add, ← wsum_add, ← wsum_mul]
    exact wsum_le fun b hb => ih b (hT b hb) s u v o e
  | ask x k ih =>
    rw [dd, dd, wt]; split_ifs
    · exact le_add_right (leaf u v o)
    · rw [← wsum_mul, ← psum_const (lawWith E (h false x s) e) (.ofReal (pot t u v o)), ← wsum_add, ← wsum_add, ← wsum_mul]
      exact wsum_le fun r _ => ih r.1.1 (hT.2 r.1.1) r.1.2 u v o r.2
  | act m op k ih =>
    rw [dd, dd, wt, ← pot_op hT.1, ENNReal.ofReal_sum_of_nonneg fun _ _ => pot_nonneg .., ← Finset.sum_add_distrib, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => ih j (hT.2 j) s _ _ _ e
  | layer l f k ih =>
    rw [dd, dd, wt, mul_add (ENNReal.ofReal _), ← add_assoc]
    refine (ih hT.2.2.2 s _ _ _ e).trans (add_le_add ?_ le_rfl)
    rw [M, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (pot_nonneg ..) (mul_nonneg (by positivity) (mass_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (step_mid X ha ha1 ht ht1 u v o)
theorem end_inv {η w D x : ℝ} (hη : η ^ 2 = 1) (hx : 0 < x) (hT : T.Caps c ok q d n) (hD : x + d ≤ D) (s u v e) :
    dd E val h η w T s u v e ≤ .ofReal (D / x) * M (u - v) + .ofReal (D * (η - w) ^ 2) * wt E val h w T s v e := by
  have leaf {x : ℝ} {d : ℕ} (hx : 0 < x) (hD : x + d ≤ D) (y z : ℝ≥0∞) : y ≤ .ofReal (D / x) * y + z :=
    le_add_right (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ((one_le_div hx).2 (le_trans (le_add_of_nonneg_right d.cast_nonneg) hD))))
  induction T generalizing s u v e q d n x with
  | ret _ => exact leaf hx hD _ _
  | draw p k ih =>
    rw [dd, wt, ← wsum_mul, ← psum_const p (_ * M _), ← wsum_add]
    exact wsum_le fun b hb => ih b hx (hT b hb) hD s u v e
  | ask y k ih =>
    rw [dd, wt]; split_ifs
    · exact leaf hx hD _ _
    · rw [← wsum_mul, ← psum_const (lawWith E (h false y s) e) (_ * M _), ← wsum_add]
      exact wsum_le fun r _ => ih r.1.1 hx (hT.2 r.1.1) hD r.1.2 u v r.2
  | act m op k ih =>
    rw [dd, wt, ← Weak.M_op_sub hT.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => ih j hx (hT.2 j) hD s _ _ e
  | layer l f k ih =>
    have D0 : 0 ≤ D := le_trans (by positivity) hD
    rw [dd, wt, mul_add (ENNReal.ofReal _), ← add_assoc]
    refine (ih (x := x + 1) (by linarith) hT.2.2.2 (by rw [Nat.cast_sub hT.2.2.1]; push_cast; linarith) s _ _ e).trans
      (add_le_add ?_ le_rfl)
    rw [M, M, M, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (mass_nonneg _)) (mul_nonneg (by positivity) (mass_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (step_end X hη hx u v) (by positivity)).trans_eq ?_)
    field_simp; ring
omit X
theorem dd_symm (w w' : ℝ) (T : Tree S Q R α) (s u v e) : dd E val h w w' T s u v e = dd E val h w' w T s v u e := by
  induction T generalizing s u v e with
  | ret a => exact Weak.M_sub_comm u v
  | draw p k ih => simp only [dd, ih]
  | ask x k ih => simp only [dd, ih, Weak.M_sub_comm u v]
  | act m op k ih => simp only [dd, ih]
  | layer l f k ih => simp only [dd, ih]
theorem run_add (w : ℝ) (φ φ' : Option β → ℝ≥0∞) (T : Tree S Q R α) (s u e) :
    run E val h fin w (fun y => φ y + φ' y) T s u e = run E val h fin w φ T s u e + run E val h fin w φ' T s u e := by
  induction T generalizing s u e with
  | ret a => simp only [run, add_mul, wsum_add]
  | draw p k ih => simp only [run, ih, wsum_add]
  | ask x k ih => simp only [run, ih, wsum_add]; split_ifs; exacts [add_mul .., rfl]
  | act m op k ih => simp only [run, ih, Finset.sum_add_distrib]
  | layer l f k ih => simp only [run, ih]
theorem leaf_gap {τ : ℝ} (hτ : 0 < τ) (u v : S.Basis → ℂ) :
    M u ≤ M v + (.ofReal (1 / (2 * τ)) * M (u - v) + .ofReal τ * (M u + M v)) := by
  have p := mass_parallelogram u v
  have a := mass_add (u + v) (u - v); have b := mass_add (((τ : ℝ) : ℂ) • (u + v)) (-(u - v))
  have c := mass_add (u + v) (-(u - v))
  rw [show u + v + (u - v) = (2 : ℂ) • u by module, mass_smul] at a
  rw [show u + v + -(u - v) = (2 : ℂ) • v by module, mass_smul] at c
  have n := mass_nonneg (((τ : ℝ) : ℂ) • (u + v) + -(u - v))
  have := mass_nonneg u; have := mass_nonneg v; have := mass_nonneg (u - v)
  rw [mass_smul, star_smul, smul_dotProduct] at b
  simp only [dotProduct_neg, Complex.neg_re, mass_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.norm_ofNat, mul_neg] at a b c
  unfold M
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_ (show 0 < 2 * τ by positivity))
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg τ) (mass_nonneg (u - v))]
/-- The mass in A less the mass outside moves by at most twice the distance, in a linear form. -/
theorem joint {w w' τ : ℝ} (hτ : 0 < τ) (A : Option β → Prop) (T : Tree S Q R α) (s u v e) :
    run E val h fin w (Textbook.ind A) T s u e + run E val h fin w' (Textbook.ind (¬ A ·)) T s v e ≤
      run E val h fin w (Textbook.ind (¬ A ·)) T s u e + run E val h fin w' (Textbook.ind A) T s v e + (.ofReal (1 / (2 * τ)) * dd E val h w w' T s u v e +
        .ofReal τ * (run E val h fin w (fun _ => 1) T s u e + run E val h fin w' (fun _ => 1) T s v e)) := by
  have leaf (x) (u v : S.Basis → ℂ) : Textbook.ind A x * M u + Textbook.ind (¬ A ·) x * M v ≤ Textbook.ind (¬ A ·) x * M u + Textbook.ind A x * M v +
      (.ofReal (1 / (2 * τ)) * M (u - v) + .ofReal τ * (1 * M u + 1 * M v)) := by
    by_cases a : A x
    · simpa [Textbook.ind, a] using leaf_gap hτ u v
    · simpa [Textbook.ind, a, Weak.M_sub_comm v u, add_comm (M v) (M u)] using leaf_gap hτ v u
  induction T generalizing s u v e with
  | ret a =>
    rw [dd, ← psum_const (lawWith E (fin a s) e) (M (u - v))]
    simp only [run, ← wsum_add, ← wsum_mul]
    exact wsum_le fun r _ => leaf _ u v
  | draw p k ih => simp only [run, dd, ← wsum_add, ← wsum_mul]; exact wsum_le fun b _ => ih b s u v e
  | ask x k ih =>
    simp only [run, dd]; split_ifs
    · exact leaf _ u v
    · simp only [← wsum_add, ← wsum_mul]; exact wsum_le fun r _ => ih r.1.1 r.1.2 u v r.2
  | act m op k ih =>
    simp only [run, dd, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun o _ => ih o s _ _ e
  | layer l f k ih => exact ih s _ _ e
/-- The game under the host b lies between the run at the pass ±1 without and with the stops. -/
theorem game_between (b : Bool) (A : Option β → Prop) (hT : T.Caps c ok q d n) (s u e) :
    (A none → fm E val (T.serve (h b) fin s) (Textbook.ind fun y => A (some y)) u e ≤ run E val h fin (if b then -1 else 1) (Textbook.ind A) T s u e) ∧
    (¬ A none → run E val h fin (if b then -1 else 1) (Textbook.ind A) T s u e ≤ fm E val (T.serve (h b) fin s) (Textbook.ind fun y => A (some y)) u e) := by
  induction T generalizing s u e q d n with
  | ret a => simp only [run, Tree.serve, fm_after, fm_ret]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | draw p k ih =>
    simp only [run, Tree.serve, fm_draw]
    exact ⟨fun a => wsum_le fun y hy => (ih y (hT y hy) s u e).1 a, fun a => wsum_le fun y hy => (ih y (hT y hy) s u e).2 a⟩
  | ask x k ih =>
    rw [run]; by_cases df : differ E h x s e
    · rw [if_pos df]; refine ⟨fun a => ?_, fun a => by simp [Textbook.ind, a]⟩
      rw [Textbook.ind, if_pos a, one_mul]
      exact fm_le E val (caps_serve (ok' := fun _ => True) fin hT (fun _ _ _ => trivial) s) (Textbook.ind_le _) u e
    · rw [if_neg df]
      have : lawWith E (h false x s) e = lawWith E (h b x s) e := by cases b; exacts [rfl, not_not.1 df]
      simp only [Tree.serve, fm_after, this]
      exact ⟨fun a => wsum_le fun r _ => (ih _ (hT.2 _) _ u _).1 a, fun a => wsum_le fun r _ => (ih _ (hT.2 _) _ u _).2 a⟩
  | act m op k ih =>
    simp only [run, Tree.serve, fm_act]
    exact ⟨fun a => Finset.sum_le_sum fun i _ => (ih i (hT.2 i) s _ e).1 a, fun a => Finset.sum_le_sum fun i _ => (ih i (hT.2 i) s _ e).2 a⟩
  | layer l f k ih =>
    have : pass l (both val h f s e) (if b then -1 else 1) u = shift l (adds val (h b) f s e) u := by
      cases b <;> simp only [pass, ev, od, both, if_true, Bool.false_eq_true, if_false] <;> push_cast <;> module
    simp only [run, Tree.serve, fm_layer, this]
    exact ih hT.2.2.2 s _ e
end Vrf.Qrom.Damp
