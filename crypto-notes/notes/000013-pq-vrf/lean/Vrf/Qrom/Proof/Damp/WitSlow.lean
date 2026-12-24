import Vrf.Qrom.Proof.Damp.WitXor
/-! # The term in ln d cannot be dropped -/
noncomputable section
namespace Vrf.Qrom.Damp.Witness
open Classical Common Matrix Quantum Quantum.Puncture
open Textbook (M Alg)
open Hiding.Wit (vec regs mass_vec dot_vec)
open Real (cos sin)
open scoped ENNReal

theorem mass_two (a b : ℝ) : mass (vec ![a, b]) = a ^ 2 + b ^ 2 := by simp [mass_vec, Fin.sum_univ_two]
theorem reflect (θ a b : ℝ) (i) : Hiding.Wit.turn (vec ![cos (θ / 2), sin (θ / 2)]) i *ᵥ vec ![a, b] =
    vec ![cos θ * a + sin θ * b, sin θ * a - cos θ * b] := by
  obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * t := ⟨θ / 2, by ring⟩
  rw [Hiding.Wit.turn_mulVec, dot_vec, Hiding.Wit.smul_vec, Hiding.Wit.vec_add, Hiding.Wit.vec_sub, mul_div_cancel_left₀ t two_ne_zero,
    Real.cos_two_mul, Real.sin_two_mul]
  congr 1; funext x
  rcases two x with rfl | rfl <;> simp [Fin.sum_univ_two]
  · ring
  · linear_combination 2 * b * Real.sin_sq_add_cos_sq t
theorem odd_step (w θ a b : ℝ) (n s) : odd flip w (steps θ (n + 1)) s (vec ![a, b]) = .ofReal ((sin θ * a - cos θ * b) ^ 2) +
    odd flip w (steps θ n) s (vec ![cos θ * a + sin θ * b, w * (sin θ * a - cos θ * b)]) := by
  change ∑ i : Fin 1, odd flip w (.layer {0} Hiding.Wit.single (steps θ n)) s
    (Hiding.Wit.turn (vec ![cos (θ / 2), sin (θ / 2)]) i *ᵥ vec ![a, b]) = _
  rw [Fin.sum_univ_one, reflect]
  refine (odd_single (D := flip) (s := s) (fun _ => rfl) w _ _).trans ?_
  congr 3
  · simp [flip]
  · funext x; rcases two x with rfl | rfl <;> simp [flip]
theorem keeps (θ a b : ℝ) : (cos θ * a + sin θ * b) ^ 2 + (sin θ * a - cos θ * b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq θ
theorem odd_mass {w : ℝ} (hw : w ^ 2 ≤ 1) (θ : ℝ) (n s) (a b : ℝ) :
    .ofReal (1 - w ^ 2) * odd flip w (steps θ n) s (vec ![a, b]) ≤ .ofReal (a ^ 2 + b ^ 2) := by
  induction n generalizing a b with
  | zero => rw [steps, odd_last, mul_zero]; exact zero_le
  | succ n ih =>
    rw [odd_step, mul_add, ← ENNReal.ofReal_mul (by linarith)]
    refine (add_le_add le_rfl (ih _ _)).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity), ← keeps θ a b]
    exact le_of_eq (congrArg _ (by ring))
/-- The amplitude on the marked point stays below t. -/
theorem odd_small {w θ t : ℝ} (hw : |w| ≤ 1) (h0 : 0 ≤ θ) (ht : θ + |w| * t ≤ t) (n s) {a b : ℝ} (m : a ^ 2 + b ^ 2 ≤ 1)
    (hb : |b| ≤ |w| * t) : odd flip w (steps θ n) s (vec ![a, b]) ≤ .ofReal (n * t ^ 2) := by
  induction n generalizing a b with
  | zero => rw [steps, odd_last]; exact zero_le
  | succ n ih =>
    have u : |sin θ * a - cos θ * b| ≤ t := by
      have a1 : |a| ≤ 1 := sq_le_one_iff_abs_le_one a |>.1 (by nlinarith)
      have := mul_le_mul (Real.abs_sin_le_abs.trans_eq (abs_of_nonneg h0)) a1 (abs_nonneg _) h0
      have := mul_le_mul (Real.abs_cos_le_one θ) hb (abs_nonneg _) zero_le_one
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]; linarith
    rw [odd_step, Nat.cast_succ, add_mul, one_mul, add_comm (_ * t ^ 2), ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (ENNReal.ofReal_le_ofReal (sq_le_sq' (abs_le.1 u).1 (abs_le.1 u).2)) (ih ?_ ?_)
    · have := keeps θ a b
      have : w ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one w).2 hw
      rw [mul_pow]; nlinarith [sq_nonneg (sin θ * a - cos θ * b)]
    · rw [abs_mul]; gcongr
theorem ratio (a : ℝ) : let w := 1 - 2 * Real.sigmoid a; (1 - w ^ 2) / (1 - |w|) ^ 2 ≤ Real.exp a + Real.exp (-a) := by
  intro w
  have p := Real.exp_pos a
  have e : w = (1 - Real.exp a) / (1 + Real.exp a) := by simp only [w, Real.sigmoid_def, Real.exp_neg]; field_simp; ring
  rw [Real.exp_neg, e]
  generalize Real.exp a = x at p
  rcases le_total x 1 with h | h
  · rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left p.le)
    rw [show 1 - (1 - x) / (1 + x) = 2 * x / (1 + x) by field_simp; ring]; field_simp; ring
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (inv_pos.2 p).le)
    rw [show 1 - -((1 - x) / (1 + x)) = 2 / (1 + x) by field_simp; ring]; field_simp; ring
theorem caps_steps (θ : ℝ) (n : ℕ) : (steps θ n).Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) n n 0 := by
  induction n with
  | zero => exact Hiding.Wit.caps_last ((mass_two 1 0).trans (by simp)) _
  | succ n ih => exact ⟨Hiding.Wit.turn_keeps ((mass_two _ _).trans (Real.cos_sq_add_sin_sq _)), fun _ =>
      ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp, by simpa using ih⟩⟩
theorem law_step (c : Bool) (s) (θ a b : ℝ) (n) : fixed (flip.F c s) ((steps θ (n + 1)).shadow (vec ![a, b])) =
    fixed (flip.F c s) ((steps θ n).shadow (vec ![cos θ * a + sin θ * b, (if c then -1 else 1) * (sin θ * a - cos θ * b)])) := by
  refine (congrArg (PMF.bind _) (funext fun i => ?_)).trans (PMF.bind_const _ _)
  beta_reduce
  rw [reflect, Hiding.Wit.fixed_layer _ fun x => Hiding.Wit.law_single _ x, Hiding.Wit.shift_vec]
  congr 3; funext x
  cases c <;> rcases two x with rfl | rfl <;> simp [flip]
theorem law_true (s) (θ t : ℝ) (n) : fixed (flip.F true s) ((steps θ n).shadow (vec ![cos t, -sin t])) =
    fixed (flip.F true s) ((steps θ 0).shadow (vec ![cos (t + n * θ), -sin (t + n * θ)])) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [law_step, show t + (n + 1 : ℕ) * θ = t + θ + n * θ by push_cast; ring, ← ih, Real.cos_add, Real.sin_add]
    congr 4 <;> [ring; (congr 1; simp only [if_true]; ring)]
theorem law_false (s) (θ : ℝ) (n) : fixed (flip.F false s) ((steps θ (2 * n)).shadow (vec ![1, 0])) =
    fixed (flip.F false s) ((steps θ 0).shadow (vec ![1, 0])) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, law_step, law_step, ← ih]
    congr 5 <;> simp
    · linear_combination Real.sin_sq_add_cos_sq θ
    · ring
theorem sums (k : ℕ) : ∑ j ∈ Finset.range k, (2 : ℝ) ^ (2 * j + 1) = 2 / 3 * (2 ^ k * 2 ^ k - 1) ∧
    ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (2 * j + 1))⁻¹ = 2 / 3 * (1 - (2 ^ k * 2 ^ k)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih.1, ih.2]; constructor <;> field_simp <;> ring
theorem each (k : ℕ) (hk : 0 < k) : let d := 2 ^ k; let A := stepper d
    Holds flip A d d 0 k ∧ Xor A ∧ apartBy flip A = 1 ∧ (2 + Real.log d) * found flip A d k none ≤ 9 / 2 := by
  intro d A
  have one : mass (vec ![1, 0]) = 1 := (mass_two 1 0).trans (by simp)
  have F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) d d 0 := ⟨one, fun _ => caps_steps _ d⟩
  have dk : (d : ℝ) = 2 ^ k := by simp [d]
  have d0 : (0 : ℝ) < d := by rw [dk]; positivity
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have l : Real.log d = k * Real.log 2 := by rw [dk, Real.log_pow]
  have l2 := Real.log_two_lt_d9
  have hJ : Real.log d ≤ k := by rw [l]; nlinarith
  have pi := Real.pi_pos
  refine ⟨holds F hJ, xor_two, ?_, ?_⟩
  · refine (apart_eq (x := fun c => if c then 1 else 0) fun c s => ?_).trans (by simp)
    cases c
    · have e : d = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
      have := law_false s (Real.pi / (2 * d)) (2 ^ (k - 1))
      rw [← e] at this
      refine (congrArg (fun p : PMF Bool => (p true).toReal) this).trans ((Hiding.Wit.fixed_last _ one one _).trans ?_)
      simp [dot_vec, Fin.sum_univ_two]
    · have := law_true s (Real.pi / (2 * d)) 0 d
      rw [Real.cos_zero, Real.sin_zero, neg_zero, zero_add, show d * (Real.pi / (2 * d)) = Real.pi / 2 by field_simp,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at this
      refine (congrArg (fun p : PMF Bool => (p true).toReal) this).trans
        ((Hiding.Wit.fixed_last _ one ((mass_two _ _).trans (by simp)) _).trans ?_)
      simp [dot_vec, Fin.sum_univ_two]
  have f := (found_le (D := flip) F d k (Sum.elim (fun _ => 1) fun j => Real.pi ^ 2 / (4 * d) *
      (Real.exp (odds d k (.inr j)) + Real.exp (-odds d k (.inr j)))) (by rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity) fun s j => by
    have w1 := ws_abs d k j
    have w2 : ws d k j ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 w1.le
    rcases j with j | j
    · exact (odd_mass w2 _ d s 1 0).trans (by simp)
    have p : 0 < 1 - |ws d k (.inr j)| := by linarith
    refine (mul_le_mul_right (odd_small (t := Real.pi / (2 * d) / (1 - |ws d k (.inr j)|)) w1.le (by positivity)
      (le_of_eq (by field_simp; ring)) d s (by simp) (by rw [abs_zero]; positivity)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ratio _) (by positivity)))
    change _ = _ * ((1 - ws d k (.inr j) ^ 2) / (1 - |ws d k (.inr j)|) ^ 2)
    field_simp; ring).2.2
  have x (j : Fin k) : Real.exp (odds d k (.inr j)) = 2 ^ (2 * j + 1 : ℕ) / d := by
    rw [← Real.exp_log d0, ← Real.exp_log (show (0 : ℝ) < 2 ^ (2 * j + 1 : ℕ) by positivity), ← Real.exp_sub, Real.log_pow, odds, l]
    congr 1; push_cast; field_simp
  have s : ∑ j : Fin k, (Real.exp (odds d k (.inr j)) + Real.exp (-odds d k (.inr j))) ≤ 4 / 3 * d := by
    simp only [Real.exp_neg, x, inv_div]
    simp only [div_eq_mul_inv (_ : ℝ) (d : ℝ), div_eq_mul_inv (d : ℝ), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range fun j => (2 : ℝ) ^ (2 * j + 1), Fin.sum_univ_eq_sum_range fun j => ((2 : ℝ) ^ (2 * j + 1))⁻¹,
      (sums k).1, (sums k).2, ← dk]
    have : 2 / 3 * (d * d - 1) * (d : ℝ)⁻¹ + d * (2 / 3 * (1 - (d * d : ℝ)⁻¹)) = 4 / 3 * d - 4 / 3 * (d : ℝ)⁻¹ := by field_simp; ring
    have := inv_pos.2 d0
    linarith
  have L := log_nonneg d
  simp only [Fintype.sum_sum_type, (grid_holds d k hJ).1, (grid_holds d k hJ).2, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum] at f
  have c : Real.log d / k = Real.log 2 := by rw [l]; field_simp
  refine (mul_le_mul_of_nonneg_left (f.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s
    (by positivity)) (by positivity)))) (by positivity)).trans (le_trans (le_of_eq (b := 2 + Real.log 2 * (Real.pi ^ 2 / 3)) ?_) ?_)
  · rw [c]; simp; field_simp
  · have : Real.pi ^ 2 / 3 ≤ 10 / 3 := by nlinarith [Real.pi_lt_d2]
    nlinarith [Real.log_two_gt_d9]
theorem slow : Slow := by
  refine ⟨each, ?_⟩
  obtain ⟨-, -, g, f⟩ := each 64 (by norm_num)
  rw [Nat.cast_pow, Real.log_pow] at f
  simp only [g]
  generalize found flip _ _ _ _ = P at f
  have p : P < 1 / 10 := by
    have := Real.log_two_gt_d9
    by_contra n
    push_cast at f
    nlinarith
  have : √P < 1 / 3 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  exact ⟨p, by linarith⟩
end Vrf.Qrom.Damp.Witness
