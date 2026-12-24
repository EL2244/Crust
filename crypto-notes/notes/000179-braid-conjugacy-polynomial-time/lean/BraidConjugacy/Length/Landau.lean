import BraidConjugacy.Statements

/-!
# Landau's bound on the order of a permutation

The order is the least common multiple of the lengths of the cycles. The lengths up to `m` contribute `exp (O(m))`,
by Chebyshev's estimate. There are at most `n / m` longer cycles, and each contributes at most `n`. The two bounds
balance at `m = √(n log n)`. The paper quotes this bound after Theorem 6.3.
-/

namespace BraidConjugacy

open Equiv

variable {α : Type*} [Fintype α] {n : ℕ}

/-- Here `k` is the number of cycles that are longer than the threshold `m`. -/
theorem orderOf_le_of_threshold (π : Perm α) (m : ℕ) :
    ∃ k, k * (m + 1) ≤ Fintype.card α ∧ orderOf π ≤ m.lcmUpto * Fintype.card α ^ k := by
  classical
  set long := π.cycleType.filter (m < ·)
  have lt (a) (ha : a ∈ long) : m < a := Multiset.of_mem_filter ha
  have sum : long.sum ≤ Fintype.card α := (Nat.le.intro (Multiset.sum_filter_add_sum_filter_not _)).trans π.sum_cycleType_le
  have dvd : orderOf π ∣ m.lcmUpto * long.prod := by
    rw [← π.lcm_cycleType, Multiset.lcm_dvd]
    intro a ha
    obtain lt | le := lt_or_ge m a
    · exact (Multiset.dvd_prod (Multiset.mem_filter.2 ⟨ha, lt⟩)).mul_left _
    · exact (Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨(Perm.one_lt_of_mem_cycleType ha).le, le⟩)).mul_right _
  exact ⟨long.card, (Multiset.card_nsmul_le_sum (a := m + 1) lt).trans sum,
    (Nat.le_of_dvd (Nat.mul_pos m.lcmUpto_pos (Multiset.prod_pos fun a ha => (lt a ha).pos)) dvd).trans
      (Nat.mul_le_mul_left _ (long.prod_le_pow_card _ fun a ha => (Multiset.le_sum_of_mem ha).trans sum))⟩

/-- **Landau's bound**, for a permutation of `n` points. -/
theorem orderOf_le_exp (card : Fintype.card α = n) (π : Perm α) :
    orderOf π ≤ Real.exp ((Real.log 4 + 5) * √(n * Real.log n)) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · have := Fintype.card_eq_zero_iff.1 card
    simp [Subsingleton.elim π 1]
  have log := Real.log_natCast_nonneg n
  have square := Real.mul_self_sqrt (mul_nonneg n.cast_nonneg log)
  have nonneg := Real.sqrt_nonneg (n * Real.log n)
  generalize √(n * Real.log n) = x at *
  obtain ⟨k, few, le⟩ := card ▸ orderOf_le_of_threshold π ⌊x⌋₊
  have few : k * (⌊x⌋₊ + 1 : ℝ) ≤ n := by exact_mod_cast few
  have long : k * Real.log n ≤ x := le_of_mul_le_mul_right (a := (⌊x⌋₊ + 1 : ℝ))
    (by nlinarith [mul_le_mul_of_nonneg_right few log, mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le nonneg])
    (by positivity)
  calc (orderOf π : ℝ) ≤ ⌊x⌋₊.lcmUpto * n ^ k := by exact_mod_cast le
    _ = Real.exp (Chebyshev.psi x + k * Real.log n) := by
      rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (Nat.cast_pos.2 (Nat.lcmUpto_pos _)), Real.exp_log (Nat.cast_pos.2 pos)]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith [Chebyshev.psi_le_const_mul_self nonneg])

/-- A permutation of the natural numbers that moves only those below `n` is a permutation of `n` points. -/
theorem exists_ofSubtype_eq {π : Perm ℕ} (fixes : ∀ i, n ≤ i → π i = i) : ∃ τ : Perm (Finset.range n), τ.ofSubtype = π :=
  ((Perm.subtypeEquivSubtypePerm (· ∈ Finset.range n)).surjective ⟨π, by simpa using fixes⟩).imp
    fun _ => congrArg Subtype.val

theorem pow_factorial_eq_one {π : Perm ℕ} (fixes : ∀ i, n ≤ i → π i = i) : π ^ n.factorial = 1 := by
  obtain ⟨τ, rfl⟩ := exists_ofSubtype_eq fixes
  have : τ ^ n.factorial = 1 := by
    simpa only [Fintype.card_perm, Fintype.card_coe, Finset.card_range] using pow_card_eq_one (x := τ)
  rw [← map_pow, this, map_one]

/-- The permutations of braids on `n` strands move only the numbers below `n`. -/
theorem fixes_of_mem_closure {L : TuplePair n} {π : Perm ℕ}
    (mem : π ∈ Subgroup.closure {π | ∃ f ∈ L, f.1.permutation = π}) {i : ℕ} (le : n ≤ i) : π i = i := by
  refine (Subgroup.closure_le (MulAction.stabilizer (Perm ℕ) i)).2 ?_ mem
  rintro _ ⟨f, -, rfl⟩
  refine Subgroup.list_prod_mem _ (List.forall_mem_map.2 fun ⟨j, sign⟩ _ => ?_)
  have := j.isLt
  cases sign <;> exact swap_apply_of_ne_of_ne (show i ≠ j by omega) (show i ≠ j + 1 by omega)

theorem landau_bound : LandauBound := by
  refine ⟨Real.log 4 + 5, fun n L => (Nat.le_floor_iff (Real.exp_pos _).le).1 (csSup_le' ?_)⟩
  rintro _ ⟨π, mem, rfl⟩
  obtain ⟨τ, rfl⟩ := exists_ofSubtype_eq fun _ => fixes_of_mem_closure mem
  rw [orderOf_injective _ Perm.ofSubtype_injective]
  exact Nat.le_floor (orderOf_le_exp (by simp) τ)

end BraidConjugacy
