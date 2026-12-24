import Forrelation.Pairs.Minors
import Forrelation.Pairs.Overlaps

/-!
# The excess overlaps in one state (inequality (4.5) and Lemma 10.3)

Here low degree enters. If the rows of a triangular matrix have degree at most `u`, then a nonzero vector lies in at most `u`
of the spaces `Mᵢ`, and the lemma on overlaps applies. It bounds the sums of `σᵢⱼ` and of `τᵢⱼ` over all pairs by plain sums of
ranks.
-/

noncomputable section
namespace Forrelation
open Finset

variable {K ι κ : Type} [Field K] [Fintype ι]

/-- A triangular matrix whose rows have degree at most `u`. The *depth* of a column is the amount by which its degree falls
short of `u`, and the nonzero columns have their depths in a given set. -/
structure Banded (g : ι → ℕ) (u : ℕ) (depths : Finset ℕ) (B : MonomialMatrix ι κ K) : Prop where
  triangular : Triangular B
  row_le : ∀ t' t, B t' t ≠ 0 → degree g t'.1 ≤ u
  depth_mem : ∀ t' t, B t' t ≠ 0 → u - degree g t.1 ∈ depths

variable [DecidableEq ι] [Fintype κ]

variable (κ) in
/-- The sum of the `n`th powers of the depths of the columns that may be nonzero. For `n = 2` this is the paper's `S₀`. -/
def depthSum (g : ι → ℕ) (u : ℕ) (depths : Finset ℕ) (n : ℕ) : Quantity ι := fun S =>
  ∑ t : Monomial ι κ, ∑ k ∈ depths, (if degree g t.1 + k = u then (k : ℝ) ^ n else 0) * countOne t.1 S

open Classical in
/-- The monomials whose columns are not zero. -/
def nonzeroColumns (B : MonomialMatrix ι κ K) : Finset (Monomial ι κ) := {t | ∃ t', B t' t ≠ 0}

namespace Banded
variable {g : ι → ℕ} {u : ℕ} {depths : Finset ℕ} {B : MonomialMatrix ι κ K} (hB : Banded g u depths B) (S : Set (ι → Bool))
include hB

theorem of_nonzero {t : Monomial ι κ} (mem : t ∈ nonzeroColumns (minor S B)) :
    t.1 ∈ S ∧ degree g t.1 ≤ u ∧ u - degree g t.1 ∈ depths := by
  obtain ⟨t', ne⟩ : ∃ t', minor S B t' t ≠ 0 := by simpa only [nonzeroColumns, mem_filter, mem_univ, true_and] using mem
  obtain ⟨-, column, ne⟩ := block_ne_zero.1 ne
  exact ⟨column, (degree_mono g (hB.triangular t' t ne)).trans (hB.row_le t' t ne), hB.depth_mem t' t ne⟩

theorem sum_le_depthSum (n : ℕ) : ∑ t ∈ nonzeroColumns (minor S B), (u - degree g t.1 : ℝ) ^ n ≤ depthSum κ g u depths n S := by
  have nonneg (t : Monomial ι κ) (k : ℕ) : 0 ≤ (if degree g t.1 + k = u then (k : ℝ) ^ n else 0) * countOne t.1 S := by
    unfold countOne
    split_ifs <;> positivity
  refine le_trans (sum_le_sum fun t mem => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => sum_nonneg fun k _ => nonneg t k)
  obtain ⟨column, le, depth⟩ := hB.of_nonzero S mem
  exact le_trans (by simp [countOne, column, le]) (single_le_sum (fun k _ => nonneg t k) depth)

/-- The rank is at most the number of columns. -/
theorem rankOn_le : rankOn B S ≤ depthSum κ g u depths 0 S := by
  refine le_trans ?_ (hB.sum_le_depthSum S 0)
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.2 (Matrix.rank_le_card_of_col_eq_zero _ fun t zero t' => by_contra fun ne =>
    zero (by simpa only [nonzeroColumns, mem_filter, mem_univ, true_and] using ⟨t', ne⟩))

variable [Infinite K]

/-- **Lemma 10.3**, for any spaces between `Wᵢ` and `Mᵢ`. A variable has as many labels as its weight, and each monomial is
marked with the labels of its variables. -/
theorem overlap_le (U : ι → Submodule K (Monomial ι κ → K)) (lower : ∀ i, spaceW B S (half i true) ≤ U i)
    (upper : ∀ i, U i ≤ spaceM B S (half i true)) :
    ∑ i, g i * ∑ j, g j * dim (U i ⊓ U j) - 2 * u * ∑ i, g i * dim (U i) + u ^ 2 * rankOn B S ≤
      depthSum κ g u depths 2 S := by
  let labels (t : Monomial ι κ) : Finset (Σ i, Fin (g i)) := ({i | t.1 i = true} : Finset ι).sigma fun _ => univ
  have card_labels (t : Monomial ι κ) : #(labels t) = degree g t.1 := by simp [labels, degree]
  have low : spaceW B S Set.univ ≤ Pi.spanSubset K {t | degree g t.1 ≤ u} :=
    columnSpan_le_spanSubset fun t' t ne _ => hB.row_le t' t (block_ne_zero.1 ne).2.2
  have overlaps := total_overlap_le (u := u) (marks := fun t => if degree g t.1 ≤ u then labels t else ∅) (U := fun l => U l.1)
    (W := spaceW B S Set.univ) (Y := fun t => Submodule.span K {(minor S B).col t}) (s := nonzeroColumns (minor S B))
    (S := labels) ?few_marks ?marked ?spanned (fun t mem => (card_labels t).trans_le (hB.of_nonzero S mem).2.1) ?contained
  case few_marks => exact fun t => by split_ifs <;> simp [*]
  case marked =>
    refine fun l v mem => Pi.mem_spanSubset_iff.2 fun t unmarked => ?_
    by_cases le : degree g t.1 ≤ u
    · exact Pi.mem_spanSubset_iff.1 (upper l.1 mem).2 t (by simpa [le, labels] using unmarked)
    · exact Pi.mem_spanSubset_iff.1 (low (upper l.1 mem).1) t le
  case spanned =>
    refine columnSpan_le_iff.2 fun t _ => ?_
    by_cases mem : t ∈ nonzeroColumns (minor S B)
    · exact le_sup (f := fun t => Submodule.span K {(minor S B).col t}) mem (Submodule.mem_span_singleton_self _)
    · rw [show (minor S B).col t = 0 from funext (by simpa [nonzeroColumns] using mem)]
      exact zero_mem _
  case contained =>
    exact fun t l mem => (Submodule.span_singleton_le_iff_mem _ _).2
      (lower l.1 (col_mem_columnSpan (by simpa [labels] using mem)))
  simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, card_labels, dim_spaceW_univ] at overlaps
  exact overlaps.trans (le_trans (sum_le_sum fun t _ => mul_le_of_le_one_right (sq_nonneg _) (dim_span_singleton_le _))
    (hB.sum_le_depthSum S 2))

omit hB in
private theorem le_weighted (weight_pos : ∀ i, 1 ≤ g i) {f : ι → ι → ℝ} (nonneg : ∀ i j, 0 ≤ f i j) :
    ∑ i, ∑ j, f i j ≤ ∑ i, g i * ∑ j, g j * f i j := sum_le_sum fun i _ =>
  (sum_le_sum fun j _ => le_mul_of_one_le_left (nonneg i j) (Nat.one_le_cast.2 (weight_pos j))).trans <|
    le_mul_of_one_le_left (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (nonneg i j))
      (Nat.one_le_cast.2 (weight_pos i))

variable [DecidableEq κ] (weight_pos : ∀ i, 1 ≤ g i)
include weight_pos

/-- Inequality (4.5): `∑ σᵢⱼ ≤ S₀ - (u - X)² w`. -/
theorem sum_sigma_le :
    ∑ i, ∑ j, sigma B i j S ≤ depthSum κ g u depths 2 S - slack g u opX (slack g u opX (rankOn B)) S := by
  have := hB.overlap_le S _ (fun _ => le_rfl) hB.triangular.spaceW_le
  simp only [hB.triangular.dim_W_inf_W, hB.triangular.dim_W, mul_add, sum_add_distrib] at this
  rw [slack_slack]
  linarith [le_weighted weight_pos (f := fun i j => sigma B i j S) fun _ _ => sigma_nonneg]

/-- Likewise `∑ τᵢⱼ ≤ S₀ - (u - Y)² w`. -/
theorem sum_tau_le :
    ∑ i, ∑ j, tau B i j S ≤ depthSum κ g u depths 2 S - slack g u opY (slack g u opY (rankOn B)) S := by
  have := hB.overlap_le S _ hB.triangular.spaceW_le fun _ => le_rfl
  simp only [hB.triangular.dim_M_inf_M, hB.triangular.dim_M, mul_add, sum_add_distrib] at this
  rw [slack_slack]
  linarith [le_weighted weight_pos (f := fun i j => tau B i j S) fun _ _ => tau_nonneg]

end Banded
end Forrelation
