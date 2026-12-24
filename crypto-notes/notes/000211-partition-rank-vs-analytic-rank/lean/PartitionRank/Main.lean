import PartitionRank.Statements
import PartitionRank.Finish.Multiplication
import PartitionRank.Forms.AsMaps

/-! # Partition rank is linear in analytic rank -/

namespace PartitionRank

/-- The paper's convention `d = k - 1 ≥ 1`. -/
theorem exists_eq_succ {k : ℕ} (hk : k ≥ 2) : ∃ d, NeZero d ∧ k = d + 1 := ⟨k - 1, ⟨by omega⟩, by omega⟩

theorem constant_pos {k : ℕ} (hk : k ≥ 2) : 0 < constant k :=
  pow_pos (mul_pos two_pos (Nat.cast_pos.2 (by omega))) _

theorem main : Main := by
  intro k hk K _ _ V _ _ _ T
  obtain ⟨d, _, rfl⟩ := exists_eq_succ hk
  grw [prank_le_prank_curryRight, Map.prank_le_mul_arank, arank_curryRight]
  simp [constant]

theorem main_large_field : MainLargeField := by
  intro k hk K _ _ V _ _ _ T large
  obtain ⟨d, _, rfl⟩ := exists_eq_succ hk
  grw [prank_le_prank_curryRight, Map.prank_le_of_large large, ← arank_curryRight]
  gcongr
  exacts [Map.arank_nonneg _, d.le_succ]

theorem exponential_constant_suffices : ExponentialConstantSuffices := by
  refine ⟨56, fun k hk K _ _ V _ _ _ T => ?_⟩
  obtain ⟨d, _, rfl⟩ := exists_eq_succ hk
  grw [prank_le_prank_curryRight, Map.prank_le_two_pow_mul_arank, arank_curryRight]

theorem partition_rank_is_attained : PartitionRankIsAttained := by
  intro k hk K _ _ V _ _ _ T
  obtain ⟨d, _, rfl⟩ := exists_eq_succ hk
  exact isLeast_csInf ⟨_, isSumOfProducts_prank_curryRight T⟩

theorem bias_formulas : BiasFormulas := by
  intro k hk K _ _ V _ _ _ T
  obtain ⟨d, _, rfl⟩ := exists_eq_succ hk
  simp only [dens_eq_pr_unif]
  exact ⟨(rpow_neg_arank T).symm, fun _ => bias_eq_expect T, bias_eq_pr T⟩

theorem analytic_rank_le_partition_rank : AnalyticRankLePartitionRank := by
  intro k hk K _ _ V _ _ _ T
  obtain ⟨d, _, rfl⟩ := exists_eq_succ hk
  exact (isSumOfProducts_prank_curryRight T).shortest.arank_le

theorem biased_forms_are_short_sums : BiasedFormsAreShortSums := by
  intro k hk K _ _ V _ _ _ T χ hχ r biased
  have := Fin.nontrivial_iff_two_le.2 hk
  rw [← bias_eq_expect T hχ, Complex.norm_of_nonneg (bias_pos T).le, ← rpow_neg_arank,
    Real.rpow_le_rpow_left_iff (one_lt_card K), neg_le_neg_iff] at biased
  exact ⟨prank T, (main k hk K V T).trans (mul_le_mul_of_nonneg_left biased (constant_pos hk).le),
    (partition_rank_is_attained k hk K V T).1⟩

end PartitionRank
