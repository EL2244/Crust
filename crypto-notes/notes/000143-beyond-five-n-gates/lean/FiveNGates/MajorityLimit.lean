import FiveNGates.FromRules

/-!
# The limit of the majority rule

As the radius grows, the majority rule cuts at most `3 / (2 π) · arccos ((1 + 2 √2) / 4)` edges for each vertex
(Example 7.3). This brings the plain cut to the figure `4.5624` of the introduction.
-/

namespace FiveNGates

open Real

/-- What the plain cut gives for `c n` gates, it also gives for fewer. -/
theorem Reaches.mono {c c' : ℝ} (h : Reaches c) (le : c' ≤ c) : Reaches c' :=
  let ⟨ε, pos, rectangles⟩ := h
  ⟨ε, pos, rectangles.mono fun n h f small =>
    h f (small.mono (Nat.floor_le_floor (mul_le_mul_of_nonneg_right le n.cast_nonneg)))⟩

theorem majority_limit_lt : 3 / (2 * π) * arccos ((1 + 2 * √2) / 4) < 0.140354 := by
  have root : 1.4142135 < √2 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have sine : 0.146976 - 0.146976 ^ 3 / 6 < sin 0.146976 := sin_gt_sub_cube (by norm_num)
  have square : ((0.146976 : ℝ) - 0.146976 ^ 3 / 6) ^ 2 ≤ sin 0.146976 ^ 2 := pow_le_pow_left₀ (by norm_num) sine.le 2
  have angle : arccos ((1 + 2 * √2) / 4) ≤ 2 * 0.146976 := by
    rw [← arccos_cos (x := 2 * 0.146976) (by norm_num) (by linarith [pi_gt_three])]
    refine arccos_le_arccos ?_
    rw [cos_two_mul_eq_one_sub]
    norm_num at square ⊢
    linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ two_pi_pos]
  linarith [pi_gt_d6]

/-- The plain cut with the majority rule reaches every constant up to `4.5624`. -/
theorem by_hand_limit {c : ℝ} (le : c ≤ 4.5624) : Reaches c := by
  obtain ⟨R, narrow⟩ := (Bisection.eventually_cutProbability_majorityRule_lt majority_limit_lt).exists
  refine Reaches.mono ?_ le
  refine plain_cut _ _ (0.140354 * 2 / 3) 0 _ (Bisection.isLocalRule_majorityRule R) (by linarith)
    (Bisection.bias_majorityRule R).le ?_ ?_ ?_ ?_ <;> norm_num

end FiveNGates
