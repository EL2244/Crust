import DenseCNF.Definitions
/-!
# The number `t`

Both the lower and the upper bound for random formulas are in terms of `t = sparsity k n m`.
-/
namespace DenseCNF
variable {k : ℕ}

theorem sparsity_nonneg (k n m : ℕ) : 0 ≤ sparsity k n m := by unfold sparsity; positivity

theorem sparsity_pow (hk : 3 ≤ k) (n m : ℕ) : sparsity k n m ^ (k - 2) = (n : ℝ) ^ (k - 1) / m := by
  rw [sparsity, one_div, show (k - 2 : ℝ) = (k - 2 : ℕ) by rw [Nat.cast_sub (by omega)]; rfl,
    Real.rpow_inv_natCast_pow (by positivity) (by omega)]

theorem sparsity_le (hk : 3 ≤ k) {n m : ℕ} (hm : n ≤ m) : sparsity k n m ≤ n := by
  refine le_of_pow_le_pow_left₀ (n := k - 2) (by omega) n.cast_nonneg ?_
  rw [sparsity_pow hk, show k - 1 = k - 2 + 1 by omega, pow_succ]
  exact div_le_of_le_mul₀ m.cast_nonneg (by positivity) (by gcongr)

end DenseCNF
