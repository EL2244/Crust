import Shared.Algebra.Codes.ReedSolomon
import Shared.Algebra.Polynomial.Roots
import Shared.Probability.Basic
/-!
# Geometric series have small bias

Take uniform elements `μ` and `ν` of a large finite field, and give the point `x` the value
`μ (1 + ν x + ⋯ + (ν x)ᵏ⁻¹)`. This is a polynomial in `x` whose coefficients come from the powering generator of Alon,
Goldreich, Håstad and Peralta. A linear combination of at most `k` such values is `μ` times a nonzero polynomial in `ν`,
so it is uniform unless `ν` is a root.
-/
noncomputable section
namespace CircuitBounds.Generators
open Finset Polynomial
variable {I L Y : Type} [Field L] [Fintype L] {point c : I → L} {S : Finset I} {k : ℕ}

theorem pr_combination_eq_zero_le (distinct : Function.Injective point) (few : S.card ≤ k) (nonzero : ∃ i ∈ S, c i ≠ 0) :
    ((unif L).pr fun ν => ∑ i ∈ S, c i * ∑ j ∈ range k, (ν * point i) ^ j = 0) ≤ k / Fintype.card L := by
  classical
  let P : L[X] := ∑ j ∈ range k, monomial j (∑ i ∈ S, point i ^ j * c i)
  have coeff (j : ℕ) : P.coeff j = if j < k then ∑ i ∈ S, point i ^ j * c i else 0 := by
    simp only [P, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  have value (ν : L) : ∑ i ∈ S, c i * ∑ j ∈ range k, (ν * point i) ^ j = P.eval ν := by
    simp only [P, eval_finsetSum, eval_monomial, mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have degree : P.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.2 fun j lt => by rw [coeff, ite_eq_right (by omega)]
  -- The coefficients do not all vanish, since a Vandermonde matrix has independent columns.
  have ne : P ≠ 0 := fun zero => by
    obtain ⟨i, mem, ne⟩ := nonzero
    refine ne (congrFun (LinearCode.eq_zero_of_power_sums (α := fun i : S => point i) (x := fun i => c i) (k := k)
      (distinct.comp Subtype.val_injective) (hammingNorm_le_card_fintype.trans (by simpa)) fun j lt => ?_) ⟨i, mem⟩)
    exact (sum_coe_sort S fun i => point i ^ j * c i).trans (by simpa [zero, lt] using (coeff j).symm)
  simp only [value]
  rw [pr_unif]
  gcongr
  exact (card_filter_eval_eq_zero_le ne _).trans degree

/-- One symbol `τ` of a nonzero linear combination of at most `k` values is nearly uniform. -/
theorem geometric_bias_le [AddGroup Y] [Fintype Y] (τ : L →+ Y) (onto : Function.Surjective τ)
    (distinct : Function.Injective point) (few : S.card ≤ k) (nonzero : ∃ i ∈ S, c i ≠ 0) (v : Y) :
    |((unif (L × L)).pr fun (ν, μ) => τ (μ * ∑ i ∈ S, c i * ∑ j ∈ range k, (ν * point i) ^ j) = v) - 1 / Fintype.card Y| ≤
      k / Fintype.card L := by
  classical
  have given (z : L) : |((unif L).pr fun μ => τ (μ * z) = v) - 1 / Fintype.card Y| ≤ if z = 0 then 1 else 0 := by
    split_ifs with zero
    · rw [← pr_unif_eq v]
      exact abs_sub_le_of_nonneg_of_le (Law.pr_nonneg ..) (Law.pr_le_one ..) (Law.pr_nonneg ..) (Law.pr_le_one ..)
    · have uniform := law_of_surjective (τ.comp (.mulRight z)) (onto.comp (mul_right_surjective₀ zero))
      rw [pr_eq_of_unif (Y := fun μ => τ (μ * z)) uniform, sub_self, abs_zero]
  refine le_trans ?_ (pr_combination_eq_zero_le distinct few nonzero)
  rw [pr_unif_prod, ← (unif L).ex_const (1 / Fintype.card Y), ← Law.ex_sub, Law.pr_eq]
  exact (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun ν => given _)

end CircuitBounds.Generators
