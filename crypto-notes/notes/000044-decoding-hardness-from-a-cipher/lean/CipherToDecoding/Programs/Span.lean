import CipherToDecoding.Programs.Determinant
import CipherToDecoding.RandomMatrices
import Shared.LinearAlgebra.Determinant

/-!
# A program for linear algebra

Lemma 10.3(b). If `A` has rank at least `j`, a random `j × j` compression `U A V` is invertible with probability at
least `1 / 16`. So one short list of compressions serves for all `A`, and determinants decide the rank. A vector lies in
the span of some others if adding it leaves the rank unchanged.
-/

namespace CipherToDecoding
open Complexity Fintype Matrix Shared

namespace Span
variable {I N : Type} [Fintype I] [Fintype N] {j n : ℕ}

/-- Each of the two random factors keeps the rank `j` with probability at least `1 / 4`. -/
theorem pr_compression_invertible {A : Matrix I N F2} (rank : j ≤ A.rank) :
    1 / 16 ≤ (unif (Matrix (Fin j) I F2 × Matrix N (Fin j) F2)).pr fun p => IsUnit (p.1 * A * p.2) := by
  have quarter := (quarter_lt_pr_isUnit (n := Fin j) (K := F2)).le
  obtain ⟨cols, full⟩ := exists_cols_rank_eq rank
  obtain ⟨B, inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (full.trans (card_fin j).symm)
  have left : (law fun U : Matrix (Fin j) I F2 => U * A.submatrix id cols) = unif _ :=
    law_of_surjective (AddMonoidHom.mk' (fun U : Matrix (Fin j) I F2 => U * A.submatrix id cols)
      fun _ _ => Matrix.add_mul _ _ _)
      fun Z => ⟨Z * B, (Matrix.mul_assoc _ _ _).trans (by rw [inverse, Matrix.mul_one])⟩
  have right (U : Matrix (Fin j) I F2) (unit : IsUnit (U * A.submatrix id cols)) :
      (law fun V : Matrix N (Fin j) F2 => U * A * V) = unif _ := by
    obtain ⟨B, inverse⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (le_antisymm (rank_le_card_height (U * A))
      ((rank_of_isUnit _ unit).ge.trans (rank_submatrix_le (U * A) id cols)))
    exact law_of_surjective (AddMonoidHom.mk' (fun V : Matrix N (Fin j) F2 => U * A * V) (Matrix.mul_add _))
      fun Z => ⟨B * Z, (Matrix.mul_assoc _ _ _).symm.trans (by rw [inverse, Matrix.one_mul])⟩
  have := (unif (Matrix (Fin j) I F2)).pr_le_ex (E := fun U => IsUnit (U * A.submatrix id cols))
    (φ := fun U => 4 * (unif (Matrix N (Fin j) F2)).pr fun V => IsUnit (U * A * V))
    (fun _ => mul_nonneg (by norm_num) (Law.pr_nonneg _ _)) fun U unit => by
      rw [pr_unif_comp (right U unit) IsUnit]
      linarith
  rw [pr_unif_comp left IsUnit, Law.ex_const_mul] at this
  rw [pr_unif_prod]
  linarith

/-- By the union bound, one short list has an invertible compression of every matrix of rank at least `j`. -/
theorem exists_compressions (hI : card I ≤ n) (hN : card N ≤ n) (j : ℕ) :
    ∃ list : Fin (16 * (n * n + 1)) → Matrix (Fin j) I F2 × Matrix N (Fin j) F2,
      ∀ A : Matrix I N F2, ¬(j ≤ A.rank ∧ ∀ t, ¬IsUnit ((list t).1 * A * (list t).2)) := by
  classical
  refine ((unif _).iid _).exists_forall_not
    ((Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ) ^ (n * n + 1)) fun A _ => ?_).trans_lt ?_)
  · by_cases rank : j ≤ A.rank
    · refine (Law.pr_mono _ fun _ => And.right).trans ?_
      rw [Law.pr_iid_forall _ fun p : Matrix (Fin j) I F2 × Matrix N (Fin j) F2 => ¬IsUnit (p.1 * A * p.2),
        card_fin, pow_mul]
      refine pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg _ _) _)
        ((pow_le_pow_left₀ (b := 15 / 16) (Law.pr_nonneg _ _) ?_ 16).trans (by norm_num)) _
      rw [Law.pr_not]
      linarith [pr_compression_invertible rank]
    · exact (Law.pr_eq_zero _ fun _ h => rank h.1).trans_le (by positivity)
  · have count : card (Matrix I N F2) ≤ 2 ^ (n * n) := card_le_two_pow_len.trans
      (Nat.pow_le_pow_right two_pos (by rw [len_matrix, len_F2, mul_one]; exact Nat.mul_le_mul hI hN))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast count.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))

/-- The size of the program that compares the rank with a given number. -/
def rankSize (n : ℕ) : ℕ := 1 + 16 * (n * n + 1) * (1 + 3 * (n ^ 3 + 1 + 1))

/-- The rank is below `j` if all compressions in the list have the determinant 0. -/
theorem programSize_rank_lt (hI : card I ≤ n) (hN : card N ≤ n) (hj : j ≤ n) :
    ProgramSize (fun A : Matrix I N F2 => if A.rank < j then (1 : F2) else 0) (rankSize n) := by
  obtain ⟨list, hits⟩ := exists_compressions hI hN j
  have det (t) : ProgramSize (fun A : Matrix I N F2 => ((list t).1 * A * (list t).2).det) (n ^ 3 + 1) :=
    ((programSize_det j).mono (Nat.succ_le_succ (Nat.pow_le_pow_left hj 3))).comp_affine
      (.of_additive fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul])
  refine (ProgramSize.prod (card_fin _).le fun t => (det t).add (.bit (.const 1))).congr fun A => F2.prod_eq_ite _ _ ?_
  have singular (M : Matrix (Fin j) (Fin j) F2) : M.det + 1 = 1 ↔ ¬IsUnit M := by
    rw [isUnit_iff_det_ne_zero, not_not, F2.add_one_eq_one_iff]
    exact F2.ne_one_iff
  simp only [singular, Finset.mem_univ, true_implies]
  refine ⟨fun low t unit => ?_, fun all => not_le.1 fun rank => hits A ⟨rank, all⟩⟩
  have := rank_mul_mul_le (list t).1 A (list t).2
  rw [rank_of_isUnit _ unit, card_fin] at this
  omega

theorem mem_span_iff_rank_eq (A : I → N → F2) (a : N → F2) : a ∈ Submodule.span F2 (Set.range A) ↔
    (Matrix.of A).rank = (Matrix.of (Sum.elim A fun _ : Unit => a)).rank := by
  have le : Submodule.span F2 (Set.range A) ≤ Submodule.span F2 (Set.range (Sum.elim A fun _ : Unit => a)) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  refine ⟨fun h => congrArg (fun S : Submodule F2 (N → F2) => Module.finrank F2 S)
    (le_antisymm le (Submodule.span_le.2 ?_)), fun h => ?_⟩
  · rintro _ ⟨i | _, rfl⟩
    exacts [Submodule.subset_span ⟨i, rfl⟩, h]
  · rw [Submodule.eq_of_le_of_finrank_eq le h]
    exact Submodule.subset_span ⟨.inr (), rfl⟩

end Span

open Classical Span in
/-- **Lemma 10.3(b).** A program of polynomial size decides whether a vector lies in the span of a list of vectors. -/
theorem programSize_mem_span : ∃ size, PolyBounded size ∧ ∀ (I N : Type) [Fintype I] [Fintype N],
    ProgramSize (fun p : (I → N → F2) × (N → F2) => if p.2 ∈ Submodule.span F2 (Set.range p.1) then (1 : F2) else 0)
      (size (card I + card N + 1)) := by
  refine ⟨fun n => 1 + (n + 1) * (1 + 3 * (1 + 3 * (rankSize n + rankSize n) + 1)), by unfold rankSize; fun_prop,
    fun I N _ _ => ?_⟩
  have before (j : Fin (card I + card N + 1 + 1)) :=
    (programSize_rank_lt (I := I) (N := N) (by omega) (by omega) (Nat.le_of_lt_succ j.2)).comp_affine
      (f := fun p : (I → N → F2) × (N → F2) => Matrix.of p.1) (IsAffine.id (α := (I → N → F2) × (N → F2))).fst
  have append : IsProj fun p : (I → N → F2) × (N → F2) => Sum.elim p.1 fun _ : Unit => p.2 := by fun_prop
  have after (j : Fin (card I + card N + 1 + 1)) :=
    (programSize_rank_lt (I := I ⊕ Unit) (N := N) (by simp) (by omega) (Nat.le_of_lt_succ j.2)).comp_affine
      (f := fun p : (I → N → F2) × (N → F2) => Matrix.of (Sum.elim p.1 fun _ => p.2)) append.isAffine
  refine (ProgramSize.prod (card_fin _).le fun j => ((before j).add (after j)).add (.bit (.const 1))).congr fun p =>
    F2.prod_eq_ite _ _ ?_
  have bound := rank_le_card_width (Matrix.of p.1)
  have bound' := rank_le_card_width (Matrix.of (Sum.elim p.1 fun _ : Unit => p.2))
  rw [mem_span_iff_rank_eq]
  generalize (Matrix.of p.1).rank = r at bound
  generalize (Matrix.of (Sum.elim p.1 fun _ : Unit => p.2)).rank = r' at bound'
  refine ⟨fun e j _ => by rw [e, CharTwo.add_self_eq_zero, zero_add], fun all => ?_⟩
  have := all ⟨max r r', by omega⟩ (Finset.mem_univ _)
  dsimp only at this
  split_ifs at this <;> first | omega | exact absurd this (by decide)

end CipherToDecoding
