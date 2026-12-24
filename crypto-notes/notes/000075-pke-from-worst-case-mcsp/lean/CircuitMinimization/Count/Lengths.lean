import CircuitMinimization.Count.Logarithms

/-! # Matching the lengths

The assumption is about circuits of the sizes s(n), and the scheme with the parameter t needs a size between σ(t) and 2σ(t). Neither
sequence ever jumps by more than a factor 2, so each large n serves some t, and each large t is served by some n. -/

noncomputable section
namespace CircuitMinimization
open Pke Filter

/-- The sequence tends to infinity, and in the end it at most doubles in each step. -/
structure GrowsSlowly (f : ℕ → ℝ) : Prop where
  tendsto : Tendsto f atTop atTop
  step : ∀ᶠ n in atTop, f (n + 1) ≤ 2 * f n

/-- Such a sequence crosses every large number, as late as we like. -/
theorem GrowsSlowly.crosses {f : ℕ → ℝ} (h : GrowsSlowly f) (N : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∃ n ≥ N, f n ≤ x ∧ x ≤ f (n + 1) ∧ f (n + 1) ≤ 2 * f n := by
  obtain ⟨N', step⟩ := eventually_atTop.1 h.step
  filter_upwards [eventually_ge_atTop (f (N + N'))] with x start
  by_contra never
  have below : ∀ k, f (N + N' + k) ≤ x := fun k => by
    induction k with
    | zero => exact start
    | succ k ih => exact le_of_not_ge fun above => never ⟨N + N' + k, by omega, ih, above, step _ (by omega)⟩
  obtain ⟨k, above⟩ := eventually_atTop.1 (h.tendsto.eventually_gt_atTop x)
  exact (below k).not_gt (above _ (by omega))

theorem match_lengths {s σ : ℕ → ℝ} (sizes : GrowsSlowly s) (needs : GrowsSlowly σ) {H Secure : ℕ → Prop}
    (h : ∀ᶠ t in atTop, ∀ n, σ t ≤ s n → s n ≤ 2 * σ t → H n → Secure t) :
    ((∃ᶠ n in atTop, H n) → ∃ᶠ t in atTop, Secure t) ∧ ((∀ᶠ n in atTop, H n) → ∀ᶠ t in atTop, Secure t) := by
  refine ⟨fun often => frequently_atTop.2 fun T => ?_, fun always => ?_⟩
  · obtain ⟨T', h⟩ := eventually_atTop.1 h
    obtain ⟨n, hard, t, later, lower, upper, step⟩ := (often.and_eventually (sizes.tendsto.eventually (needs.crosses (T + T')))).exists
    exact ⟨t, by omega, h t (by omega) n lower (upper.trans step) hard⟩
  · obtain ⟨N, always⟩ := eventually_atTop.1 always
    filter_upwards [h, needs.tendsto.eventually (sizes.crosses N)] with t h ⟨n, late, lower, upper, step⟩
    exact h (n + 1) upper (by linarith) (always _ (by omega))

/-- The sequence c n (log n)^a tends to infinity, and in the end it grows by at most one half in each step. -/
theorem nearly_linear {c a : ℝ} (pos : 0 < c) (nonneg : 0 ≤ a) (le : a ≤ 1) : Tendsto (fun n : ℕ => c * n * log₂ n ^ a) atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, c * (n + 1 : ℕ) * log₂ (n + 1 : ℕ) ^ a ≤ 3 / 2 * (c * n * log₂ n ^ a) := by
  constructor
  · refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.const_mul_atTop pos)
    filter_upwards [log₂_tendsto.eventually_ge_atTop 1] with n one
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow one nonneg)
  filter_upwards [log₂_tendsto.eventually_ge_atTop 5, eventually_ge_atTop 5] with n long large
  have large' : (5 : ℝ) ≤ n := by exact_mod_cast large
  have same : log₂ n ≤ log₂ (n + 1 : ℕ) := log₂_le_log₂ (by linarith) (Nat.cast_le.2 n.le_succ)
  have next : log₂ (n + 1 : ℕ) ≤ (n.log2 + 1 : ℕ) :=
    (log₂_le_log₂ (Nat.cast_pos.2 n.succ_pos) (Nat.cast_le.2 (Nat.succ_le_of_lt Nat.lt_log2_self))).trans (log₂_two_pow _).le
  rw [Nat.cast_succ n.log2] at next
  have power := rpow_le_mul_rpow (x := log₂ (n + 1 : ℕ)) (y := log₂ n) (k := 6 / 5) (by linarith) (by norm_num)
    (by linarith [Real.log2_le_logb n]) nonneg le
  calc _ ≤ c * (5 / 4 * n) * (6 / 5 * log₂ n ^ a) := mul_le_mul (mul_le_mul_of_nonneg_left (by push_cast; linarith) pos.le) power
        (Real.rpow_nonneg (by linarith) a) (by positivity)
    _ = _ := by ring

theorem sizes_grow_slowly {c a : ℝ} (pos : 0 < c) (nonneg : 0 ≤ a) (le : a ≤ 1) : GrowsSlowly fun n => ⌊c * n * log₂ n ^ a⌋₊ := by
  obtain ⟨tendsto, step⟩ := nearly_linear pos nonneg le
  refine ⟨tendsto_atTop.2 fun x => (tendsto.eventually_ge_atTop (x + 1)).mono fun n h => ?_, ?_⟩
  · linarith [Nat.lt_floor_add_one (c * n * log₂ n ^ a)]
  · filter_upwards [step, tendsto.eventually_ge_atTop 4] with n step large
    refine (Nat.cast_le.2 (Nat.floor_mono step)).trans ((Nat.floor_le (by linarith)).trans ?_)
    linarith [Nat.lt_floor_add_one (c * n * log₂ n ^ a)]

theorem needs_grow_slowly {a : ℝ} (nonneg : 0 ≤ a) (le : a ≤ 1) : GrowsSlowly fun t => Nat.log 2 t * log₂ (Nat.log 2 t) ^ a := by
  simp only [← Nat.log2_eq_log_two]
  obtain ⟨tendsto, step⟩ := nearly_linear one_pos nonneg le
  simp only [one_mul] at tendsto step
  refine ⟨tendsto.comp tendsto_log2, ?_⟩
  filter_upwards [tendsto_log2.eventually (step.and (tendsto.eventually_ge_atTop 0)), eventually_ge_atTop 1] with t ⟨step, pos⟩ one
  have lower : t.log2 ≤ (t + 1).log2 := (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le (by omega)).trans t.le_succ)
  have upper : (t + 1).log2 < t.log2 + 1 + 1 := (Nat.log2_lt (by omega)).2 (by
    have := Nat.lt_log2_self (n := t); rw [pow_succ]; omega)
  obtain same | next : (t + 1).log2 = t.log2 ∨ (t + 1).log2 = t.log2 + 1 := by omega
  · rw [same]; linarith
  · rw [next]; linarith

/-- If a < b, then s/(log s)^b is o(n) for s = c n (log n)^a. Also n and s are polynomially related. -/
theorem level_is_sublinear {c a b : ℝ} (pos : 0 < c) (nonneg : 0 ≤ a) (lt : a < b) (le : b ≤ 1) {q : ℕ} (q_pos : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ s, s = ⌊c * n * log₂ n ^ a⌋₊ → s ≤ n ^ 2 ∧ n ≤ s ^ 2 ∧ ⌊s / log₂ s ^ b⌋₊ ≤ n / q := by
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [log₂_tendsto.eventually_ge_atTop 1, cast.eventually (mul_log₂_le_rpow c one_pos), cast.eventually_gt_atTop 0,
    (cast.const_mul_atTop pos).eventually_ge_atTop 2, (cast.const_mul_atTop (mul_pos pos pos)).eventually_ge_atTop 4,
    (log₂_rpow_tendsto (sub_pos.2 lt)).eventually_ge_atTop (2 * c * q)] with n one small n_pos two four gap s hs
  have power := Real.one_le_rpow one nonneg
  have upper : s ≤ c * n * log₂ n ^ a := hs ▸ Nat.floor_le (by positivity)
  have lower : c * n / 2 ≤ s := by have := hs ▸ Nat.lt_floor_add_one (c * n * log₂ n ^ a); nlinarith
  have n_le : (n : ℝ) ≤ (s : ℝ) ^ 2 := le_trans (by nlinarith) (pow_le_pow_left₀ (by positivity) lower 2)
  have logs := log₂_le_of_le_sq n_pos n_le
  refine ⟨?_, by exact_mod_cast n_le, (Nat.le_div_iff_mul_le q_pos).2 (Nat.cast_le (α := ℝ).1 ?_)⟩
  · have linear := (Real.rpow_le_rpow_of_exponent_le one (lt.le.trans le)).trans (Real.rpow_one _).le
    rw [Real.rpow_one] at small
    exact_mod_cast (by nlinarith [mul_le_mul_of_nonneg_left linear (mul_pos pos n_pos).le] : (s : ℝ) ≤ (n : ℝ) ^ 2)
  have denominator : 0 < log₂ s ^ b := Real.rpow_pos_of_pos (by linarith) b
  have compare := rpow_le_mul_rpow (by linarith) one_le_two logs (nonneg.trans lt.le) le
  rw [show log₂ n ^ b = log₂ n ^ a * log₂ n ^ (b - a) by rw [← Real.rpow_add (by linarith), add_sub_cancel]] at compare
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) q.cast_nonneg).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ denominator]
  have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left gap (by linarith)).trans compare) n_pos.le
  linarith [mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg q)]

end CircuitMinimization
