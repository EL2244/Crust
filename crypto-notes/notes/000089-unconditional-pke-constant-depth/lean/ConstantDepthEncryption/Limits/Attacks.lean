import ConstantDepthEncryption.Limits.Climbing
import ConstantDepthEncryption.TreeScheme

/-!
# Where the tree scheme stops (Proposition 4.1)

Eve attacks the trees for the different primes side by side. They have at most `(log log n) / 4` levels, so she needs only a
little more depth, or a little more size, than Theorem 1.1 allows her.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Filter

/-- **Proposition 4.1 (a), for the tree scheme itself.** Its key is found by `n` gates in depth `log log n`. -/
theorem treeScheme_climbed : ∀ᶠ ℓ : ℕ in atTop, KeyRecovered (treeScheme ℓ) (2 ^ ℓ) ℓ.log2 := by
  have size : ∀ᶠ ℓ in atTop, arity ℓ * (2 * executions ℓ * nodeCost (executions ℓ)) ≤ 2 ^ ℓ := by growth
  have depth : ∀ᶠ ℓ in atTop, 2 ≤ Nat.log 2 ℓ := by growth
  filter_upwards [eventually_large, size, depth] with ℓ large size depth
  refine (combine_broken fun p => (climbing_attack (large.fits p).1).mono le_rfl ?_).mono (le_trans ?_ size) le_rfl
  · have := few_levels p ℓ
    rw [Nat.log2_eq_log_two]
    omega
  · exact Nat.mul_le_mul_right _ (Nat.card_eq_fintype_card.trans_le (card_smallPrimes_le ℓ))

/-- **Proposition 4.1 (b), for the tree scheme itself.** Its key is found by `2 ^ (log n) ^ (log log n)` gates in depth 3. -/
theorem treeScheme_tabulated : ∀ᶠ ℓ : ℕ in atTop, KeyRecovered (treeScheme ℓ) (2 ^ ℓ ^ ℓ.log2) 3 := by
  have size : ∀ᶠ ℓ : ℕ in atTop,
      arity ℓ * (executions ℓ * (executions ℓ ^ ℓ ^ (Nat.log 2 ℓ / 4) + 1) ^ 4) ≤ 2 ^ ℓ ^ ℓ.log2 := by
    have small : ∀ᶠ ℓ in atTop, arity ℓ ≤ 2 ^ ℓ ∧ executions ℓ ≤ 2 ^ ℓ := by growth
    have exponent : ∀ᶠ ℓ : ℕ in atTop, ℓ + (ℓ + (ℓ * ℓ ^ (Nat.log 2 ℓ / 4) + 1) * 4) ≤ ℓ ^ ℓ.log2 := by growth
    filter_upwards [small, exponent] with ℓ ⟨arity_le, executions_le⟩ exponent
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos exponent)
    rw [pow_add, pow_add, pow_mul, pow_succ 2, mul_two, pow_mul]
    gcongr
    exact Nat.one_le_pow _ _ (Nat.two_pow_pos ℓ)
  filter_upwards [eventually_large, size, eventually_gt_atTop 0] with ℓ large size pos
  refine (combine_broken fun p => table_attack (δ := ℓ) (large.fits p).1 (fun l mem => ?_)
    (Nat.pow_le_pow_right pos (few_levels p ℓ)) (Nat.pow_pos pos)).mono (le_trans ?_ size) le_rfl
  · exact (length_le_of_mem_phases _ (rule_mem_of_mem_widening mem)).trans ((Nat.le_self_pow two_ne_zero _).trans large.degree)
  · exact Nat.mul_le_mul_right _ (Nat.card_eq_fintype_card.trans_le (card_smallPrimes_le ℓ))

/-- **Proposition 4.1.** -/
theorem attacks : Statements.Attacks := by
  obtain ⟨pk, sk, ct, E, properties, same⟩ := exists_tree_family
  refine ⟨pk, sk, ct, E, properties, ?_⟩
  filter_upwards [same, tendsto_log2.eventually (treeScheme_climbed.and treeScheme_tabulated), eventually_gt_atTop 0]
    with n same ⟨climbed, tabulated⟩ pos
  exact ⟨same.broken (climbed.mono (Nat.log2_self_le pos.ne') le_rfl), same.broken tabulated⟩

end ConstantDepthEncryption
