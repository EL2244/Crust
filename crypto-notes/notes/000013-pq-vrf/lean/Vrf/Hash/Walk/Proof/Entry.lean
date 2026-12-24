import Vrf.Hash.Walk.Proof.Check
import Vrf.Hash.Walk.Proof.Tails
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Finset Quantum.Textbook
open scoped ENNReal
open Check
theorem force_eq {β : Type} (x : ℕ) (k : ℕ → β) : force x k = k x := by cases x <;> rfl
theorem forceL_eq {β : Type} (x : List ℕ) (k : List ℕ → β) : forceL x k = k x := by
  induction x generalizing k with
  | nil => rfl
  | cons a l ih => rw [forceL, force_eq, ih]
theorem forceM_eq {β : Type} (x : List (List ℕ)) (k : List (List ℕ) → β) : forceM x k = k x := by
  induction x generalizing k with
  | nil => rfl
  | cons a l ih => rw [forceM, forceL_eq, ih]
theorem one_pos : 0 < one := Nat.pos_of_ne_zero (by decide +kernel)
theorem one_cast : (one : ℝ) = 2 ^ 320 := by rw [one, Nat.cast_pow, Nat.cast_ofNat]
theorem unit_pos : (0 : ℝ) < unit := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by decide +kernel))
theorem ln_low : (lnLow : ℝ) / unit ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; rw [lnLow, unit]; norm_num at this ⊢; linarith
theorem ln_high : Real.log 2 ≤ (lnHigh : ℝ) / unit := by
  have := Real.log_two_lt_d9; rw [lnHigh, unit]; norm_num at this ⊢; linarith
theorem two_pow_exp (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]
theorem halves {p : ℝ} (h1 : p ≤ 1) {P N : ℕ} (h : p ≤ Real.exp (((N : ℝ) - P) / unit)) :
    p ≤ (2 ^ (320 - (P - N) / lnHigh) : ℕ) / one := by
  set n := (P - N) / lnHigh with hn
  have : p * 2 ^ n ≤ 1 := by
    rcases n.eq_zero_or_pos with e | e
    · simpa [e] using h1
    have h2 : n * lnHigh ≤ P - N := Nat.div_mul_le_self _ _
    have h3 : N ≤ P := by
      by_contra k; rw [hn, Nat.sub_eq_zero_of_le (by omega)] at e; simp at e
    have h4 : (n : ℝ) * lnHigh ≤ P - N := by exact_mod_cast h2
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [two_pow_exp, ← Real.exp_add, Real.exp_le_one_iff]
    have h5 : (n : ℝ) * Real.log 2 ≤ (P - N) / unit :=
      (mul_le_mul_of_nonneg_left ln_high (Nat.cast_nonneg n)).trans
        (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h4 unit_pos.le)
    rw [← neg_sub, neg_div]; linarith
  rw [one_cast, le_div_iff₀ (by positivity)]; push_cast
  have k : (2 : ℝ) ^ 320 ≤ 2 ^ n * 2 ^ (320 - n) := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  rcases le_total p 0 with e | e
  · exact (mul_nonpos_of_nonpos_of_nonneg e (by positivity)).trans (by positivity)
  · calc _ ≤ p * (2 ^ n * 2 ^ (320 - n)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) this
theorem log_ratio {a Z j : ℕ} (ha : 0 < a) (h : a * 2 ^ j ≤ Z) :
    ((j * lnLow + 2 * (Z - a * 2 ^ j) * unit / (Z + a * 2 ^ j) : ℕ) : ℝ) / unit ≤ Real.log (Z / a) := by
  set A : ℕ := a * 2 ^ j with hA
  have A0 : (0 : ℝ) < A := by rw [hA]; positivity
  have AZ : (A : ℝ) ≤ Z := Nat.cast_le.2 h
  have x0 : (0 : ℝ) ≤ (Z - A) / A := div_nonneg (by linarith) A0.le
  have e : (Z / a : ℝ) = 2 ^ j * (1 + (Z - A) / A) := by
    have : (a : ℝ) ≠ 0 := by positivity
    rw [hA]; push_cast; field_simp; ring
  have l := Real.le_log_one_add_of_nonneg x0
  have e2 : 2 * (((Z : ℝ) - A) / A) / ((Z - A) / A + 2) = 2 * (Z - A) / (Z + A) := by
    have : (0 : ℝ) < Z + A := by linarith
    rw [div_add' _ _ _ A0.ne', show (Z : ℝ) - A + 2 * A = Z + A by ring]; field_simp
  have f : ((2 * (Z - A) * unit / (Z + A) : ℕ) : ℝ) / unit ≤ 2 * (Z - A) / (Z + A) := by
    rw [div_le_iff₀ unit_pos]
    refine Nat.cast_div_le.trans_eq ?_
    push_cast [Nat.cast_sub h]; ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add, add_div, Nat.cast_mul, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ln_low (Nat.cast_nonneg j)) (f.trans (e2 ▸ l))
/-- p is a chance times at most exp(extra), and it obeys the exponential bound at the mean a / b. -/
theorem chernoff_sound {a b z extra : ℕ} (ha : 0 < a) (hb : 0 < b) {p : ℝ} (h1 : p ≤ 1)
    (h : ∀ s : ℝ, 0 ≤ s → p ≤ Real.exp (extra / unit) * (Real.exp (s * (a / b)) / (1 + s) ^ z)) :
    p ≤ chernoff a b z extra / one := by
  unfold chernoff; split
  · rwa [div_self (Nat.cast_pos.2 one_pos).ne']
  rename_i hz
  rw [force_eq]
  have a0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have b0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have aZ : (a : ℝ) ≤ (z * b : ℕ) := Nat.cast_le.2 (by omega)
  have hj : a * 2 ^ Nat.log2 (z * b / a) ≤ z * b := by
    rw [mul_comm, ← Nat.le_div_iff_mul_le ha]; exact Nat.log2_self_le (Nat.div_pos (by omega) ha).ne'
  have l := log_ratio ha hj
  refine halves h1 ((h ((z * b : ℕ) / a - 1) (by rw [sub_nonneg, one_le_div a0]; exact aZ)).trans ?_)
  generalize Nat.log2 (z * b / a) * lnLow + _ = w at l ⊢
  rw [add_sub_cancel, ← Real.exp_log (x := (z * b : ℕ) / a) (div_pos (a0.trans_le aZ) a0), Real.exp_log (div_pos (a0.trans_le aZ) a0)]
  have e : (((z * b : ℕ) : ℝ) / a) ^ z = Real.exp (z * Real.log ((z * b : ℕ) / a)) := by
    rw [Real.exp_nat_mul, Real.exp_log (div_pos (a0.trans_le aZ) a0)]
  rw [e, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  have f : ((a * unit / b : ℕ) : ℝ) / unit ≤ a / b := by
    rw [div_le_iff₀ unit_pos]; refine Nat.cast_div_le.trans_eq ?_; push_cast; ring
  have g : (((z * b : ℕ) : ℝ) / a - 1) * (a / b) = z - a / b := by push_cast; field_simp
  have k := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg z)
  have u := unit_pos.ne'
  have r : (((z * unit + extra : ℕ) : ℝ) - (z * w + a * unit / b : ℕ)) / unit =
      z + extra / unit - z * (w / unit) - (a * unit / b : ℕ) / unit := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; field_simp; ring
  rw [g, r]; linarith
theorem choose_le (Q e : ℕ) : ((2 ^ e * Q).choose Q : ℝ) ≤ Real.exp (choices Q e / unit) := by
  refine (Nat.choose_le_pow_div _ _).trans ?_
  have u := unit_pos.ne'
  have : (choices Q e : ℝ) / unit = Q * (e * (lnHigh / unit)) + Q := by rw [choices]; push_cast; field_simp; ring
  rw [this, Real.exp_add, Real.exp_nat_mul]; push_cast
  rw [mul_pow, mul_div_assoc]
  gcongr
  · rw [two_pow_exp, Real.exp_le_exp]; exact mul_le_mul_of_nonneg_left ln_high (Nat.cast_nonneg e)
  · exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg Q) Q
theorem lt_floor (N D : ℕ) (hD : 0 < D) : (N : ℝ) / D ≤ (N / D + 1 : ℕ) := by
  rw [div_le_iff₀ (Nat.cast_pos.2 hD)]; exact_mod_cast (by rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add hD).le)
theorem pr_le_one' {α : Type} (p : PMF α) (E : α → Prop) : pr p E ≤ 1 := by
  rw [pr_mean]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one _ _)
variable {Q e : ℕ} [NeZero (2 ^ e * Q)]
theorem tail_choices (m z : ℕ) (s : ℝ) (hs : 0 ≤ s) : pr (table (2 ^ e * Q) Q m) (z ≤ ·) ≤
    Real.exp (choices Q e / unit) * (Real.exp (s * (m / (2 ^ e : ℕ))) / (1 + s) ^ z) := by
  have hQ : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => NeZero.ne (2 ^ e * Q) (by simp [h])
  refine (tails _ Q m z (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e))).1.trans
    (mul_le_mul (choose_le Q e) ((trials_bounds _ m z _ _ (le_of_eq ?_)).2 s hs) ENNReal.toReal_nonneg (by positivity))
  rw [(means _ Q m).1]; push_cast; field_simp
theorem entry_sound (m z : ℕ) (hz : 0 < z) : pr (table (2 ^ e * Q) Q m) (z ≤ ·) ≤ entry Q e m z / one := by
  unfold entry; split
  · rw [pr_mean, (mean_ind_eq_zero _ _).2 fun g hg k => by have := table_le hg; omega]; simp
  have t0 := NeZero.pos (2 ^ e * Q)
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left t0
  have hm : 0 < m := by omega
  have o := (Nat.cast_pos (α := ℝ)).2 one_pos
  have three := (tails _ Q m z (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e))).2.2
  have mean3 : ∑ n ∈ range m, ((Q + n : ℕ) : ℝ) / (2 ^ e * Q : ℕ) ≤ (m * (2 * Q + m - 1) : ℕ) / (2 * (2 ^ e * Q) : ℕ) := by
    have : ((2 ^ e * Q : ℕ) : ℝ) ≠ 0 := by positivity
    rw [(means _ Q m).2, Nat.cast_mul m, Nat.cast_sub (by omega), Nat.cast_mul 2 (2 ^ e * Q)]
    generalize ((2 ^ e * Q : ℕ) : ℝ) = T at this; push_cast; refine le_of_eq ?_; field_simp; ring
  have tb := trials_bounds _ m z (Q + ·) _ mean3
  simp only [force_eq, Nat.cast_min, ← min_div_div_right o.le]
  refine le_min (le_min (chernoff_sound (Nat.mul_pos hm (by omega)) (by omega) (pr_le_one' _ _) fun s hs => ?_)
    (chernoff_sound hm (Nat.two_pow_pos e) (pr_le_one' _ _) (tail_choices m z))) ?_
  · simpa using three.trans (tb.2 s hs)
  · split
    · refine (three.trans tb.1).trans ?_
      rw [le_div_iff₀ o]
      refine le_trans (le_of_eq ?_) (lt_floor _ _ (by positivity))
      generalize m * (2 * Q + m - 1) = a; generalize 2 * (2 ^ e * Q) = b
      push_cast; rw [div_pow]; ring
    · rw [div_self o.ne']; exact pr_le_one' _ _
/-- Above the grid, G(m) passes (1 + 1/d) m / 2^e with chance at most 2^-20. -/
theorem far_sound {d M m z : ℕ} (hd : 0 < d) (h : (choices Q e + 14 * unit) * (2 ^ e * (d * (2 * d + 1))) ≤ M * unit) (hm : M ≤ m)
    (hz : (1 + 1 / d : ℝ) * m / 2 ^ e ≤ z) : pr (table (2 ^ e * Q) Q m) (z ≤ ·) ≤ 1 / 2 ^ 20 := by
  have d0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine (tail_choices m z (1 / d) (by positivity)).trans ?_
  have l := Real.le_log_one_add_of_nonneg (x := 1 / d) (by positivity)
  have e1 : (1 + 1 / d : ℝ) ^ z = Real.exp (z * Real.log (1 + 1 / d)) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have k := mul_le_mul hz l (by positivity) (Nat.cast_nonneg z)
  have h' : ((choices Q e : ℝ) + 14 * unit) * (2 ^ e * (d * (2 * d + 1))) ≤ m * unit := by
    exact_mod_cast h.trans (Nat.mul_le_mul_right _ hm)
  have u := unit_pos
  have h2 : (choices Q e : ℝ) / unit + 14 ≤ m / (2 ^ e * (d * (2 * d + 1))) := by
    rw [le_div_iff₀ (by positivity), div_add' _ _ _ u.ne', div_mul_eq_mul_div, div_le_iff₀ u]; exact h'
  have h3 : 1 / d * ((m : ℝ) / (2 ^ e : ℕ)) - (1 + 1 / d) * m / 2 ^ e * (2 * (1 / d) / (1 / d + 2)) =
      - (m / (2 ^ e * (d * (2 * d + 1)))) := by push_cast; field_simp; ring
  rw [e1, ← Real.exp_sub, ← Real.exp_add]
  refine (Real.exp_le_exp.2 (show _ ≤ -(14 : ℕ) * (1 : ℝ) by push_cast at h3 ⊢; linarith)).trans ?_
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, one_div]
  refine inv_anti₀ (by positivity) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) ?_ 14))
  have := Real.exp_one_gt_d9; linarith
end Vrf.Hash.Walk
