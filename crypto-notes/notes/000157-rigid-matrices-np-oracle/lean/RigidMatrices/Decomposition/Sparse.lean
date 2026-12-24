import RigidMatrices.Definitions
import Shared.LinearAlgebra.Rank

/-!
# Sparse matrices and decompositions

Nonzero entries are counted in each row and each column, so that a product of sparse matrices is sparse.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {l m n ι R : Type} {s t r r' : ℕ}

/-- Each row has at most `s` nonzero entries. -/
def RowSparse [Zero R] (s : ℕ) (M : Matrix m n R) : Prop :=
  ∀ u, ∃ support : Finset n, #support ≤ s ∧ ∀ v ∉ support, M u v = 0

/-- Each row and each column has at most `s` nonzero entries. -/
structure Sparse [Zero R] (s : ℕ) (M : Matrix m n R) : Prop where
  rows : RowSparse s M
  columns : RowSparse s Mᵀ

/-- `M` has an `(r, s)`-decomposition: it is an `s`-sparse matrix plus a matrix of rank at most `r`. -/
def Decomposable [Field R] [Fintype n] (r s : ℕ) (M : Matrix m n R) : Prop := ∃ S, Sparse s S ∧ (M - S).rank ≤ r

namespace RowSparse

theorem mono [Zero R] {M : Matrix m n R} (h : RowSparse s M) (le : s ≤ t) : RowSparse t M :=
  fun u => (h u).imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem of_support {R' : Type} [Zero R] [Zero R'] {M : Matrix m n R} {M' : Matrix m n R'} (h : RowSparse s M)
    (zeros : ∀ u v, M u v = 0 → M' u v = 0) : RowSparse s M' :=
  fun u => (h u).imp fun _ h => ⟨h.1, fun v hv => zeros u v (h.2 v hv)⟩

theorem zero [Zero R] : RowSparse s (0 : Matrix m n R) := fun _ => ⟨∅, by simp, fun _ _ => rfl⟩

theorem add [AddZeroClass R] {M M' : Matrix m n R} (h : RowSparse s M) (h' : RowSparse t M') :
    RowSparse (s + t) (M + M') := fun u => by
  classical
  obtain ⟨A, hA, zA⟩ := h u
  obtain ⟨B, hB, zB⟩ := h' u
  refine ⟨A ∪ B, (card_union_le A B).trans (by omega), fun v hv => ?_⟩
  rw [mem_union, not_or] at hv
  rw [Matrix.add_apply, zA v hv.1, zB v hv.2, add_zero]

theorem mul [NonUnitalNonAssocSemiring R] [Fintype m] {M : Matrix l m R} {M' : Matrix m n R} (h : RowSparse s M)
    (h' : RowSparse t M') : RowSparse (s * t) (M * M') := fun u => by
  classical
  obtain ⟨A, hA, zA⟩ := h u
  choose B hB zB using h'
  refine ⟨A.biUnion B, (card_biUnion_le_card_mul A B t fun w _ => hB w).trans (by gcongr), fun v hv => ?_⟩
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun w _ => ?_
  by_cases hw : w ∈ A
  · rw [zB w v fun h => hv (mem_biUnion.2 ⟨w, hw, h⟩), mul_zero]
  · rw [zA w hw, zero_mul]

theorem iff_card [Zero R] [DecidableEq R] [Fintype n] {M : Matrix m n R} :
    RowSparse s M ↔ ∀ u, #{v | M u v ≠ 0} ≤ s := by
  refine forall_congr' fun u => ⟨fun ⟨A, hA, zA⟩ => le_trans (card_le_card fun v hv => ?_) hA, fun h => ⟨_, h, by simp⟩⟩
  by_contra out
  simp [zA v out] at hv

end RowSparse

namespace Sparse

theorem mono [Zero R] {M : Matrix m n R} (h : Sparse s M) (le : s ≤ t) : Sparse t M := ⟨h.1.mono le, h.2.mono le⟩

/-- A matrix that vanishes wherever a sparse one does is sparse. -/
theorem of_support {R' : Type} [Zero R] [Zero R'] {M : Matrix m n R} {M' : Matrix m n R'} (h : Sparse s M)
    (zeros : ∀ u v, M u v = 0 → M' u v = 0) : Sparse s M' :=
  ⟨h.1.of_support zeros, h.2.of_support fun v u => zeros u v⟩

theorem transpose [Zero R] {M : Matrix m n R} (h : Sparse s M) : Sparse s Mᵀ := ⟨h.2, h.1⟩

theorem zero [Zero R] : Sparse s (0 : Matrix m n R) := ⟨.zero, .zero⟩

theorem add [AddZeroClass R] {M M' : Matrix m n R} (h : Sparse s M) (h' : Sparse t M') : Sparse (s + t) (M + M') :=
  ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem neg [AddGroup R] {M : Matrix m n R} (h : Sparse s M) : Sparse s (-M) := h.of_support fun _ _ h => by simp [h]

theorem smul {A : Type} [Zero R] [SMulZeroClass A R] {M : Matrix m n R} (h : Sparse s M) (a : A) : Sparse s (a • M) :=
  h.of_support fun _ _ h => by simp [h]

theorem sum [AddCommMonoid R] {M : ι → Matrix m n R} (I : Finset ι) (h : ∀ i ∈ I, Sparse s (M i)) :
    Sparse (#I * s) (∑ i ∈ I, M i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | insert i I hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem mul [CommSemiring R] [Fintype m] {M : Matrix l m R} {M' : Matrix m n R} (h : Sparse s M) (h' : Sparse t M') :
    Sparse (s * t) (M * M') :=
  ⟨h.1.mul h'.1, by rw [transpose_mul, Nat.mul_comm]; exact h'.2.mul h.2⟩

theorem diagonal [Zero R] [DecidableEq n] (d : n → R) : Sparse 1 (Matrix.diagonal d) := by
  have h : RowSparse 1 (Matrix.diagonal d) := fun u =>
    ⟨{u}, by simp, fun v hv => diagonal_apply_ne d fun h => hv (by simp [h])⟩
  exact ⟨h, by rwa [diagonal_transpose]⟩

end Sparse

namespace Decomposable

variable [Field R] [Fintype n] {M : Matrix m n R}

/-- A decomposition consists of a sparse part and two thin factors. -/
theorem iff_factors [Fintype m] :
    Decomposable r s M ↔ ∃ (S : Matrix m n R) (A : Matrix m (Fin r) R) (B : Matrix (Fin r) n R),
      Sparse s S ∧ M = S + A * B := by
  simp only [Decomposable, rank_le_iff_exists_mul, sub_eq_iff_eq_add', exists_and_left]

theorem mono (h : Decomposable r s M) (hr : r ≤ r') (hs : s ≤ t) : Decomposable r' t M :=
  h.imp fun _ h => ⟨h.1.mono hs, h.2.trans hr⟩

end Decomposable

end RigidMatrices
