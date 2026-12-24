import CircuitBounds.Main
/-!
# The ranges of the theorems contain true lower bounds

The constants `C` of Theorems 1.1 and 1.2 are not specified. Whatever they are, for large `n` the ranges of `s` contain
`2 ^ (n / 4)`, and some function needs more gates than that.
-/
namespace CircuitBounds
open ProofSystems Filter

theorem superpolynomial_two_pow_quarter : Shared.Superpolynomial fun n => 2 ^ (n / 4) := fun c => by
  have quarter : Tendsto (fun n : ℕ => n / 4) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  filter_upwards [quarter.eventually (eventually_pow_le_two_pow (2 * c)), eventually_ge_atTop 20] with n small large
  have five : 5 ≤ n / 4 := by omega
  have rest : n ≤ 4 * (n / 4) + 3 := by omega
  refine le_trans ?_ small
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) c

/-- **Up to `2 ^ (n / 4)` gates, Circuit_s(f) is unsatisfiable for some `f`.** -/
theorem eventually_unsatisfiable : ∀ᶠ n : ℕ in atTop, ∀ s, 0 < s → s ≤ 2 ^ (n / 4) →
    ∃ f : Input n → Bool, ¬(circuitFormula s f).Satisfiable := by
  filter_upwards [superpolynomial_two_pow_quarter 2, eventually_ge_atTop 12] with n square large s pos small
  have nodes : n + s + 2 ≤ 2 ^ (n / 4 + 1) := by rw [pow_succ]; nlinarith
  obtain ⟨f, Ψ, sub, hard, -⟩ := Barrier.exists_small_unsatisfiable_part pos nodes
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  exact ⟨f, fun ⟨x, holds⟩ => hard ⟨x, fun C mem => holds C (sub mem)⟩⟩

/-- **For every constant and every depth, the hypotheses on `s` are met by an unsatisfiable formula.** -/
theorem ranges_contain_unsatisfiable (C : ℝ) (pos : 0 < C) (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ (s : ℕ) (f : Input n → Bool),
    (C * n) ^ (25 * d) ≤ s ∧ s ≤ 2 ^ n ∧ C * n * Λ n ≤ s ∧ n * Real.logb 2 n ^ 3 ≤ s ∧
      ¬(circuitFormula s f).Satisfiable := by
  filter_upwards [eventually_unsatisfiable, superpolynomial_two_pow_quarter (2 * (25 * d)), superpolynomial_two_pow_quarter 4,
    Algebraic.eventually_mul_Λ_le C, tendsto_natCast_atTop_atTop.eventually_ge_atTop C, eventually_ge_atTop (1 : ℕ)]
    with n hard frege algebraic slow large one
  obtain ⟨f, hard⟩ := hard _ (Nat.two_pow_pos _) le_rfl
  have logs : (n * Real.logb 2 n ^ 3 : ℝ) ≤ (2 ^ (n / 4) : ℕ) := calc
    (n * Real.logb 2 n ^ 3 : ℝ) ≤ n * n ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 one)) (Real.logb_two_le_self n.cast_nonneg) 3) n.cast_nonneg
    _ = (n ^ 4 : ℕ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast algebraic
  refine ⟨_, f, ?_, Nat.pow_le_pow_right two_pos (Nat.div_le_self n 4), ?_, logs, hard⟩
  · calc (C * n) ^ (25 * d) ≤ ((n : ℝ) * n) ^ (25 * d) := by gcongr
      _ = (n ^ (2 * (25 * d)) : ℕ) := by push_cast; rw [pow_mul _ 2, sq]
      _ ≤ _ := by exact_mod_cast frege
  · calc C * n * Λ n = n * (C * Λ n) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left slow n.cast_nonneg).trans logs

end CircuitBounds
