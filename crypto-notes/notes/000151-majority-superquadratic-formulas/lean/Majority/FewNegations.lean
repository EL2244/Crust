import Majority.Circuits
import Majority.Circuits.Depth
import Majority.Circuits.LogStar

/-!
# How many negations does linear size need? (Section 17.2)

In a circuit of linear size there is room for about (log* n) / 2 rounds of the argument. A round makes almost log n NOT
gates constant (`Rounds`), or else all the NOT gates in a range of levels (`Depth`). For majority, parity and inverters,
some NOT gate must be left at the end.

One last round, for the output, treats majority and parity alike. We go straight to the asymptotic bounds, and do not
state the explicit inequalities of Lemmas 17.5 and 17.6.
-/

namespace Majority
open Complexity Filter Real Circuits

/-- Each round adds two levels to the tower. -/
theorem logStar_next_le {c : ℕ} (hc : 20 ≤ c) (t : ℕ) : logStar (2 * next^[t] c) ≤ logStar (2 * c) + 2 * t := by
  have exponential (c : ℕ) (hc : 20 ≤ c) : 2 ^ 9 * c ^ 2 ≤ 2 ^ c := by
    induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ c hc ih => rw [pow_succ 2 c]; nlinarith
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have large := hc.trans ((Nat.le_mul_of_pos_left c (Nat.two_pow_pos t)).trans (two_pow_mul_le_next (by omega) t))
    rw [Function.iterate_succ_apply']
    generalize next^[t] c = d at *
    have once := logStar_le_succ (m := 2 * next d) (le_of_eq_of_le (by rw [next]; ring) (η_le (c := d) (by omega)))
    have twice := logStar_le_succ (m := 2 ^ (d + 9) * d ^ 2) (n := 2 * d) (by
      rw [two_mul, pow_add, pow_add, mul_assoc]; exact Nat.mul_le_mul_left _ (exponential d large))
    omega

/-- After (1/2 - δ) log* n rounds, c is still at most log n. -/
theorem eventually_rounds {c : ℕ} (hc : 20 ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, (next^[t + 1] c : ℕ) ≤ logb 2 n ∧ (1 / 2 - δ) * logStar n ≤ t := by
  filter_upwards [eventually_ge_atTop (2 ^ next c), eventually_le_logStar ((logStar (2 * c) + 5) / δ)] with n start large
  obtain ⟨t, below, above⟩ : ∃ t, 2 ^ next^[t + 1] c ≤ n ∧ n < 2 ^ next^[t + 1 + 1] c := by
    by_contra! h
    have all (t) : 2 ^ next^[t + 1] c ≤ n := Nat.rec start h t
    have := Nat.lt_two_pow_self.trans_le (all n)
    have := (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by omega))).trans_le
      (two_pow_mul_le_next (c := c) (by omega) (n + 1))
    omega
  refine ⟨t, ?_, ?_⟩
  · exact (le_logb_iff_pow_le one_lt_two (Nat.cast_pos.2 ((Nat.two_pow_pos _).trans_le below))).2 (by exact_mod_cast below)
  · have count : logStar n ≤ logStar (2 * c) + 5 + 2 * t := by
      have := logStar_le_succ above.le
      have := (logStar_mono (Nat.le_mul_of_pos_left _ two_pos)).trans (logStar_next_le hc (t + 1 + 1))
      omega
    replace count : (logStar n : ℝ) ≤ logStar (2 * c) + 5 + 2 * t := by exact_mod_cast count
    linarith [(div_le_iff₀ hδ).1 large, Nat.cast_nonneg (α := ℝ) (logStar (2 * c))]

/-- If the NOT gates can be made constant in these rounds, then each round must fix nearly n nodes. -/
theorem logb_le_of_inRounds {n c t μ : ℕ} {κ : Type} {C : Circuit (Fin n) κ} (rounds : InRounds C μ t (notNodes C fun _ => True))
    (basis : C.Over andOrNot) (h : MajorityParityOrInverter C) (hμ : 0 < μ) (hn : 2 ≤ n) (size : C.size ≤ c * n)
    (room : (next^[t + 1] (3 * (c + 7)) : ℕ) ≤ logb 2 n) : logb 2 n < logb 2 (logb 2 n) + logb 2 μ := by
  have lt := rounds.no_room (c := c + 7) basis h hμ hn (by omega) (size.trans (Nat.mul_le_mul_right n (by omega)))
  rw [← logb_mul (logb_pos one_lt_two (Nat.one_lt_cast.2 hn)).ne' (by positivity)]
  refine logb_lt_logb one_lt_two (by positivity) (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right room μ.cast_nonneg))
  exact_mod_cast lt

/-- **Theorem 17.3(a).** -/
theorem linear_size_negations : LinearSizeNegations := by
  intro c ε hε
  obtain ⟨δ, hδ, small, le⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ δ ≤ ε / 2 :=
    ⟨_, lt_min (by norm_num) (half_pos hε), min_le_left _ _, min_le_right _ _⟩
  filter_upwards [eventually_ge_atTop 2, eventually_le_logStar 1, eventually_rounds (c := 3 * (c + 7)) (by omega) hδ,
    show ∀ᶠ n : ℕ in atTop, logb 2 (logb 2 n) + 1 ≤ δ * logb 2 n by growth]
  rintro n hn star ⟨t, room, many⟩ error κ C basis h size
  have t0 : (0 : ℝ) < t := (mul_pos (by linarith) (by linarith)).trans_le many
  have bound := logb_le_of_inRounds (inRounds_of_few basis (Nat.lt_mul_div_succ _ (Nat.cast_pos.1 t0)).le) basis h
    (Nat.two_pow_pos _) hn size room
  rw [Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow, Nat.cast_succ] at bound
  have perRound : (1 - δ) * logb 2 n ≤ negations C / t := by linarith [Nat.cast_div_le (α := ℝ) (m := negations C) (n := t)]
  have log := (logb_pos one_lt_two (Nat.one_lt_cast.2 hn)).le
  calc _ ≤ (1 - δ) * logb 2 n * ((1 / 2 - δ) * logStar n) := by
        linarith [mul_nonneg (by nlinarith : 0 ≤ (1 - δ) * (1 / 2 - δ) - (1 / 2 - ε)) (mul_nonneg log (logStar n).cast_nonneg)]
    _ ≤ (1 - δ) * logb 2 n * t := mul_le_mul_of_nonneg_left many (mul_nonneg (by linarith) log)
    _ ≤ _ := (le_div_iff₀ t0).1 perRound

/-- **Theorem 17.3(b).** -/
theorem log_depth_negations : LogDepthNegations := by
  refine fun c => ⟨2 * c + 20, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_le_logStar 1,
    eventually_rounds (c := 3 * (c + 7)) (by omega) (δ := 1 / 4) (by norm_num)]
  rintro n hn star ⟨t, room, many⟩ κ C basis h size ⟨level, graded⟩
  have t0 : 0 < t := Nat.cast_pos (α := ℝ) |>.1 (by linarith)
  have n0 : (0 : ℝ) < n := by positivity
  have log := logb_pos one_lt_two (Nat.one_lt_cast.2 hn)
  -- Each round takes 2r levels.
  obtain ⟨r, deep, tight⟩ : ∃ r, c * Nat.log 2 n ≤ 2 * t * r ∧ 2 * t * r ≤ c * Nat.log 2 n + 2 * t :=
    ⟨_, (Nat.lt_mul_div_succ _ (by omega)).le, Nat.add_le_add_right (Nat.mul_div_le _ _) _⟩
  have rounds := (inRounds_of_depth (level := fun j => level j) basis graded (lt_max_of_lt_left one_pos)
    (le_max_right 1 (negations C * 2 ^ r)) t).mono (Z' := notNodes C fun _ => True)
    fun w ⟨j, e, neg, _⟩ => ⟨j, e, neg, (level j).2.trans_le deep⟩
  have bound := logb_le_of_inRounds rounds basis h (lt_max_of_lt_left one_pos) hn size room
  have ν0 : 0 < negations C := Nat.pos_of_ne_zero fun e => by
    simp only [e, zero_mul, Nat.max_zero, Nat.cast_one, logb_one] at bound
    linarith [logb_two_le_self log.le]
  rw [max_eq_right (Nat.mul_pos ν0 (Nat.two_pow_pos r)), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    logb_mul (by positivity) (by positivity), logb_two_two_pow] at bound
  -- The terms r and log log n are both O(log n / t), since t ≤ log log n.
  have few : t ≤ logb 2 (logb 2 n) := by
    refine (le_logb_iff_pow_le one_lt_two log).2 (le_trans ?_ room)
    exact_mod_cast (Nat.pow_le_pow_right two_pos t.le_succ).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans (two_pow_mul_le_next (c := 3 * (c + 7)) (by omega) (t + 1)))
  have square : logb 2 (logb 2 n) ^ 2 ≤ 4 * logb 2 n := by
    have root : logb 2 (√(logb 2 n) ^ 2) ≤ 2 * √(logb 2 n) := by
      rw [logb_pow]; push_cast; linarith [logb_two_le_self (sqrt_nonneg (logb 2 n))]
    rw [sq_sqrt log.le] at root
    linarith [pow_le_pow_left₀ (t.cast_nonneg.trans few) root 2, sq_sqrt log.le]
  replace tight : (2 * t * r : ℝ) ≤ c * Nat.log 2 n + 2 * t := by exact_mod_cast tight
  have loss : logb 2 (logb 2 n) + r ≤ (2 * c + 20) / logStar n * logb 2 n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left many (add_nonneg (t.cast_nonneg.trans few) r.cast_nonneg),
      mul_le_mul_of_nonneg_left few (t.cast_nonneg.trans few), logb_two_le_self log.le,
      mul_le_mul_of_nonneg_left (natLog_two_le_logb n) c.cast_nonneg]
  rw [← logb_le_logb one_lt_two (rpow_pos_of_pos n0 _) (Nat.cast_pos.2 ν0), logb_rpow_eq_mul_logb_of_pos n0]
  linarith

end Majority
