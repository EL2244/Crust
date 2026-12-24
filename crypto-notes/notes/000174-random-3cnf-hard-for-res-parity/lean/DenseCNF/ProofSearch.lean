import DenseCNF.ProofSearch.Satisfiable
import DenseCNF.ProofSearch.Unsatisfiable
import DenseCNF.ProofSearch.Reduction
import DenseCNF.ProofSearch.Consequences
/-!
# Hardness of proof search (Section 11.3)

A 3-CNF `F` is mapped to a formula `Φ` which asserts that `F` has a small refutation: a tree that tries all `2 ^ n`
assignments with only about `n³` nodes on each level (`Formula`). This is false for reasons of size. A solution of `F`
exposes it by following a single branch (`Satisfiable`). Without one, it cannot be noticed by looking at few nodes at a
time, and the gadget on each node turns that into a lower bound on size (`Selector`, `Unsatisfiable`).
-/
namespace DenseCNF
open ProofSystems Search

/-- For large `n` the tree does not fit, and the lower bound on `log S` exceeds the hundredth root of the length. -/
theorem Search.exists_large_depth : ∃ n₀ : ℕ, ∀ n ≥ n₀, addressLength n < n ∧
    (((64 * n ^ 2 + 12) * (8 * n ^ 3) ^ 2 * (addressLength n + 6) : ℕ) : ℝ) ^ (1 / 100 : ℝ) ≤
      ((n ^ 3 : ℕ) * (1 / 4) / (2 + 4 * (n + 2 * addressLength n)) ^ 2 : ℝ) ^ (1 / 10 : ℝ) / 5 := by
  growth

/-- **Theorem 11.7.** -/
theorem proof_search : ProofSearch := by
  obtain ⟨n₀, large⟩ := exists_large_depth
  refine ⟨reduce n₀, 112, polyTime_reduce n₀, fun F width => ?_⟩
  let n := depth n₀ F
  obtain ⟨few_leaves, exponent⟩ := large n (by unfold n depth; omega)
  have room := le_two_pow_addressLength n
  have fits : F.length ≤ 2 ^ addressLength n := by
    have : F.length ≤ n := by unfold n depth; omega
    have := Nat.le_self_pow three_ne_zero n
    omega
  simp only [reduce, size_rename, satisfiable_iff_table fits (lt_depth n₀ F), Nat.cast_le]
  refine ⟨?longer, ?unsatisfiable, fun ⟨a, solution⟩ => ?easy, fun no_solution => ?hard⟩
  case longer =>
    calc F.size ≤ n := by unfold n depth; omega
      _ ≤ n * 2 ^ addressLength n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      _ ≤ (n * 2 ^ addressLength n) ^ 2 := Nat.le_self_pow two_ne_zero _
      _ ≤ _ := le_size_formula
  case unsatisfiable => exact mt (satisfiable_of_rename _) (formula_unsatisfiable few_leaves)
  case easy => exact hasResolutionRefutation_rename _ (short_refutation a (Nat.succ_pos _) solution)
  case hard =>
    refine needsSize_rename _ number_injective ((no_short_refutation (by simpa using no_solution) room).mono ?_)
    grw [size_formula_le (length_table_le width), two_pow_addressLength_le]
    · exact Real.rpow_le_rpow_of_exponent_le one_le_two exponent
    all_goals norm_num

theorem hard_to_approximate : HardToApproximate := hardToApproximate_of proof_search

theorem not_automatable : NotAutomatable := notAutomatable_of proof_search

end DenseCNF
