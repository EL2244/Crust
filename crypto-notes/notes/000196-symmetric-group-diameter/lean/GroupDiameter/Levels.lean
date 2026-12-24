import GroupDiameter.Tuples

/-! # Levels (Section 6)

A property of `k` points occurs in an `ℓ`-tuple once for each choice of `k` coordinates. So the traces on tuples of all
lengths `ℓ ≤ n / 2` are combinations of one sequence of numbers `b_k`, with the coefficients `C(ℓ, k)`. -/

noncomputable section

open Equiv Finset UnitaryRep YoungDiagram

namespace GroupDiameter

variable {n k ℓ t : ℕ} {ν : Law (Perm (Fin n))}

/-- The level of a Young diagram: the number of its cells below the first row. -/
abbrev level (Y : YoungDiagram) : ℕ := Y.tail.card

/-- The paper's `b_k(ν)`: the trace on one copy of level `k`, which has `f^α` copies of the irreducible representation
`(n - k, α)` for each partition `α` of `k`. -/
def levelTrace (k : ℕ) (ν : Law (Perm (Fin n))) : ℝ :=
  ∑ Y ∈ ofCard n with level Y = k, Y.tail.numTableaux * tr (specht n Y) ν

/-- **Lemma 6.1**, which is Young's rule, for traces. -/
theorem fixedTuples_eq_sum_range (hℓ : 2 * ℓ ≤ n) :
    fixedTuples ℓ ν = ∑ k ∈ range (n + 1), ℓ.choose k * levelTrace k ν := by
  rw [fixedTuples_eq_tr, tr_eq_sum_specht, ← sum_fiberwise_of_maps_to (g := level) (t := range (n + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [levelTrace, mul_sum]
    refine sum_congr rfl fun Y mem => ?_
    obtain ⟨hY, rfl⟩ := mem_filter.1 mem
    rw [multiplicity_specht_tuples_of_le (mem_ofCard.1 hY) hℓ, Nat.cast_mul, mul_assoc]
  · exact fun Y hY => mem_range.2 (Nat.lt_succ_of_le (Nat.le.intro (Y.card_tail_add_rowLen.trans (mem_ofCard.1 hY))))

/-- Level 0 is the constant functions. -/
theorem levelTrace_zero : levelTrace 0 ν = 1 := by
  have : fixedTuples 0 ν = 1 := by
    have (σ : Perm (Fin n)) (x : Tuple n 0) : σ • x = x := Function.Embedding.ext (·.elim0)
    simp [fixedTuples, this]
  simpa [fixedTuples_eq_sum_range (ℓ := 0) n.zero_le, sum_range_succ'] using this

/-- Equation (7): `T_ℓ(ν) = 1 + ∑ C(ℓ, k) b_k(ν)`. -/
theorem fixedTuples_eq_sum_levels (hℓ : 2 * ℓ ≤ n) :
    fixedTuples ℓ ν = 1 + ∑ k ∈ Icc 1 n, ℓ.choose k * levelTrace k ν := by
  rw [fixedTuples_eq_sum_range hℓ, show range (n + 1) = insert 0 (Icc 1 n) by ext; simp; omega, sum_insert (by simp)]
  simp [levelTrace_zero]

namespace PositiveDefinite

variable (hν : PositiveDefinite ν)
include hν

theorem levelTrace_nonneg (k : ℕ) : 0 ≤ levelTrace k ν :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hν.tr_nonneg _)

/-- Inequality (8): if `T_t(ν) ≤ 2`, then `b_k(ν) ≤ 1 / C(t, k)`. -/
theorem choose_mul_levelTrace_le (ht : 2 * t ≤ n) (mixes : fixedTuples t ν ≤ 2) (hk : k ∈ Icc 1 n) :
    t.choose k * levelTrace k ν ≤ 1 := by
  have := single_le_sum (fun k _ => mul_nonneg (t.choose k).cast_nonneg (hν.levelTrace_nonneg k)) hk
  rw [fixedTuples_eq_sum_levels ht] at mixes
  linarith

/-- Doubling the walk squares the eigenvalues of each level. -/
theorem levelTrace_sq_le (k : ℕ) : levelTrace k (ν ^ 2) ≤ levelTrace k ν ^ 2 := by
  refine (sum_le_sum fun Y _ => ?_).trans
    (sum_sq_le_sq_sum_of_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hν.tr_nonneg _))
  rw [mul_pow]
  exact mul_le_mul (by exact_mod_cast Nat.le_self_pow two_ne_zero _) (hν.tr_pow_le _ one_le_two)
    ((hν.pow 2).tr_nonneg _) (sq_nonneg _)

end PositiveDefinite

end GroupDiameter
