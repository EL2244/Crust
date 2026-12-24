import Shared.Complexity.Math.Roots
import SparseSearchToDecision.QuantitativeStatements
import SparseSearchToDecision.Recovery
import SparseSearchToDecision.Statistic

/-!
# The reduction for general predicates (Theorem 7.1)

The distinguisher gives a statistic that depends on the key (Section 7), and the statistic gives a list that contains
the key (Section 8).
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

namespace Recovery

/-- A fixed power of `ℓ` is at most a constant times `2 ^ ℓ`. -/
theorem pow_le_mul_two_pow {j : ℕ} (pos : 0 < j) (ℓ : ℕ) : ℓ ^ j ≤ j ^ j * 2 ^ ℓ :=
  calc ℓ ^ j ≤ (j * 2 ^ (ℓ / j)) ^ j :=
        Nat.pow_le_pow_left ((Nat.lt_mul_div_succ ℓ pos).le.trans (Nat.mul_le_mul_left j Nat.lt_two_pow_self)) j
    _ = j ^ j * 2 ^ (ℓ / j * j) := by rw [mul_pow, pow_mul]
    _ ≤ j ^ j * 2 ^ ℓ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self ℓ j))

/-- In the range (5.1) we have `L ≤ n ^ (t / (t + 2))`, so a quantity `n ^ O(L)` stays below `2 ^ n`. -/
theorem pow_le_two_pow_of_inRange {C c t n m b L : ℕ} (h : InRange C t n m b L)
    (large : 2 * (c * (t + 2)) ^ (t + 2) < C) : (n ^ L) ^ c ≤ 2 ^ n := by
  obtain ⟨ℓ, lower, upper⟩ := exists_le_pow_le_mul one_lt_two (one_le_two.trans h.two_le)
  have exponent : (ℓ * L * c) ^ (t + 2) ≤ n ^ (t + 2) :=
    calc _ = ℓ ^ (t + 2) * L ^ (t + 2) * c ^ (t + 2) := by rw [mul_pow, mul_pow]
      _ ≤ (t + 2) ^ (t + 2) * (2 * n) * n ^ t * c ^ (t + 2) := by
          gcongr ?_ * ?_ * _
          · exact (pow_le_mul_two_pow (by omega) ℓ).trans (Nat.mul_le_mul_left _ upper)
          · exact h.pow_L_le (by omega)
      _ = 2 * (c * (t + 2)) ^ (t + 2) * (n ^ t * n) := by
          rw [mul_pow]
          generalize (t + 2) ^ (t + 2) = constant
          ring
      _ ≤ n * (n ^ t * n) := Nat.mul_le_mul_right _ (large.le.trans h.large)
      _ = n ^ (t + 2) := by ring
  calc (n ^ L) ^ c ≤ ((2 ^ ℓ) ^ L) ^ c := by gcongr
    _ = 2 ^ (ℓ * L * c) := by rw [pow_mul, pow_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (le_of_pow_le_pow_left₀ (by omega) n.zero_le exponent)

end Recovery

/-- **Theorem 7.1.** -/
theorem predicate_reduction : PredicateReduction := by
  intro k t P three t_le nonconstant immune
  obtain ⟨C₁, statistic_of_distinguisher⟩ := exists_statistic nonconstant immune
  obtain ⟨C₂, list_of_statistic⟩ := listsKey_of_statistic k
  -- The number `T = (n ^ L) ^ a` will bound every parameter of the statistic.
  obtain ⟨a, a_large⟩ : ∃ a, C₁ + k + t + 48 ≤ a := ⟨_, le_rfl⟩
  obtain ⟨C, C_statistic, C_range, C_samples, C_size⟩ : ∃ C, C₁ ≤ C ∧ 2 * (a * C₂ * (t + 2)) ^ (t + 2) < C ∧
      C₂ * 2 ^ 23 * k ^ 2 ≤ C ∧ a * C₂ + C₁ + 2 ≤ C :=
    ((eventually_ge_atTop _).and <| (eventually_gt_atTop _).and <| (eventually_ge_atTop _).and <|
      eventually_ge_atTop _).exists
  refine ⟨C, fun model n m b L s N m' _ _ D inRange n_le circuit advantage longer enough => ?_⟩
  have ⟨_, _, L_pos, two_le_b, _, _⟩ := inRange
  have n_le_T : n ≤ n ^ L := Nat.le_self_pow L_pos.ne' n
  have two : 2 ≤ n ^ L := inRange.two_le.trans n_le_T
  have b_le : b ≤ n ^ L := inRange.b_le.trans n_le_T
  have L_le : L ≤ n ^ L := (inRange.L_le (by omega)).trans n_le_T
  have m_le : m ≤ (n ^ L) ^ t := (inRange.m_le (by omega)).trans (Nat.pow_le_pow_left n_le_T t)
  have bits_le : 2 ^ (k * L) ≤ (n ^ L) ^ k := pow_mul' n k L ▸ Nat.pow_le_pow_left inRange.two_le _
  have below_exponential : ((n ^ L) ^ a) ^ C₂ ≤ 2 ^ n :=
    pow_mul (n ^ L) a C₂ ▸ Recovery.pow_le_two_pow_of_inRange inRange C_range
  have samples : C₂ * (2 ^ 23 * b * L * m) * (k * L) ^ 2 * Nat.log 2 n ≤ m' :=
    calc _ = C₂ * 2 ^ 23 * k ^ 2 * (b * L ^ 3 * m) * Nat.log 2 n := by ring
      _ ≤ C * (b * L ^ 3 * m) * Nat.log 2 n := by gcongr
      _ ≤ m' := enough
  have statistic := statistic_of_distinguisher model n m b L s D (inRange.mono C_statistic) circuit advantage
  show ListsKey model P N m' ((s + 1) * n ^ (C * L)) (n ^ (C * L)) (1 - 1 / n)
  rw [pow_mul'] at statistic ⊢
  have list := list_of_statistic model P n N _ m' _ _ ((n ^ L) ^ a)
    (statistic.mono le_rfl le_rfl (by positivity) (by pow_bound)) (Nat.mul_pos (by omega) L_pos) (by pow_bound)
    (n_le.trans (Nat.le_mul_of_pos_left m (by positivity))) (by pow_bound) below_exponential longer samples
  exact list.mono le_rfl (by pow_bound) (by pow_bound)

end SparseSearchToDecision
