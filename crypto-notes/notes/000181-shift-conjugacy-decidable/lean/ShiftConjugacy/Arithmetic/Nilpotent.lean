import Mathlib
/-!
# Nilpotent matrices over ℚ

A matrix is nilpotent exactly when all its powers have trace 0, and then its size bounds the exponent. This is what
makes the radical of a ring of matrices the kernel of a trace form.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ}

theorem pow_eq_zero_of_card_le {n : ℕ} (h : IsNilpotent M) (hn : Fintype.card ι ≤ n) : M ^ n = 0 :=
  pow_eq_zero_of_le hn <| by
    simpa [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] using M.aeval_self_charpoly

/-- A matrix all of whose powers have trace 0 is nilpotent. The projection onto its eventual range is a combination of
these powers, and a projection of trace 0 is 0. -/
theorem nilpotent_of_traces (M : Matrix ι ι ℚ) (h : ∀ k, (M ^ (k + 1)).trace = 0) : IsNilpotent M := by
  obtain ⟨q, factor, unit⟩ := M.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd M.charpoly_monic.ne_zero 0
  generalize M.charpoly.rootMultiplicity 0 = m at factor
  rw [C_0, sub_zero] at factor unit
  obtain ⟨u, v, bezout⟩ := (irreducible_X.coprime_iff_not_dvd.2 unit).pow_left (m := m + 1)
  set E := aeval M (u * X ^ (m + 1)) with hE
  have fixes (p : ℚ[X]) : aeval M (p * X ^ m) * E = aeval M (p * X ^ m) := by
    have : p * X ^ m * (u * X ^ (m + 1)) = p * X ^ m - p * v * M.charpoly := by
      linear_combination p * X ^ m * bezout + p * v * factor
    rw [← map_mul, this, map_sub, map_mul _ _ M.charpoly, aeval_self_charpoly, mul_zero, sub_zero]
  have projection : IsIdempotentElem E := by have := fixes (u * X); rwa [mul_assoc, ← pow_succ'] at this
  have trace : E.trace = 0 := by simp [hE, aeval_eq_sum_range (p := u), Finset.sum_mul, ← pow_add, ← add_assoc, h]
  have zero : E = 0 := toLin'.map_eq_zero_iff.1 <|
    LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (projection.map toLinAlgEquiv') (E.trace_toLin'_eq.trans trace)
  exact ⟨m, by simpa [zero] using (fixes 1).symm⟩

/-- A matrix that is strictly triangular, for some ranking of the indices, is nilpotent. -/
theorem nilpotent_of_decreasing (s : ι → ℝ) (h : ∀ j k, M j k ≠ 0 → s k < s j) : IsNilpotent M := by
  have zero (j k) (le : (-s) k ≤ (-s) j) : M j k = 0 := by_contra fun ne => (h j k ne).not_ge (neg_le_neg_iff.1 le)
  have triangular : M.BlockTriangular (-s) := fun j k lt => zero j k lt.le
  have blocks (a) : M.toSquareBlock (-s) a = 0 := Matrix.ext fun j k => zero j k (k.2.trans j.2.symm).le
  have := M.aeval_self_charpoly
  simp only [triangular.charpoly, blocks, charpoly_zero, Finset.prod_pow_eq_pow_sum, aeval_X_pow] at this
  exact ⟨_, this⟩

end ShiftConjugacy.Arithmetic
