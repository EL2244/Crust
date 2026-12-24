import Shared.LinearAlgebra.BlockDeterminant

/-! # The characteristic polynomial

Similar matrices, and what the Cayley-Hamilton theorem says about powers, over any commutative ring. -/

open Finset Polynomial

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R)

theorem charpoly_natDegree_le : A.charpoly.natDegree ≤ Fintype.card n := by
  nontriviality R
  exact A.charpoly_natDegree_eq_dim.le

@[simp] theorem charpoly_coeff_card : A.charpoly.coeff (Fintype.card n) = 1 := by
  nontriviality R
  rw [← A.charpoly_natDegree_eq_dim, A.charpoly_monic.coeff_natDegree]

/-- Similar matrices have the same characteristic polynomial. -/
theorem charpoly_conj {P Q : Matrix n n R} (h : Q * P = 1) : (P * A * Q).charpoly = A.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The power `Aⁿ` of an `n × n` matrix is a combination of the lower powers. -/
theorem pow_card_eq_neg_sum :
    A ^ Fintype.card n = -∑ k ∈ range (Fintype.card n), A.charpoly.coeff k • A ^ k := by
  have := A.aeval_self_charpoly
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le A.charpoly_natDegree_le), sum_range_succ, charpoly_coeff_card,
    one_smul] at this
  exact eq_neg_of_add_eq_zero_right this

/-- Every power of an `n × n` matrix lies in any subspace that contains the first `n` powers. -/
theorem pow_mem_of_forall_lt_card {V : Submodule R (Matrix n n R)} (h : ∀ k < Fintype.card n, A ^ k ∈ V) (k : ℕ) :
    A ^ k ∈ V := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · exact h k hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_card_eq_neg_sum, neg_mul, Finset.sum_mul]
  refine V.neg_mem (V.sum_mem fun j hj => ?_)
  rw [smul_mul_assoc, ← pow_add]
  exact V.smul_mem _ (ih _ (Nat.add_lt_add_right (mem_range.1 hj) l))

end Matrix
