import Shared.LinearAlgebra.RankNormalForm
import Shared.LinearAlgebra.Blocks

/-! # The rank of block matrices and of Kronecker products

Upper bounds come from a factorization, and lower bounds from a restriction to an identity matrix. -/

open Module Submodule
open scoped Kronecker

namespace Matrix

variable {K L ι m m' n n' : Type*} [Field K] [Field L] [Fintype n] [Fintype n']

/-! ## Two blocks -/

theorem rank_fromCols_le (A : Matrix m n K) (B : Matrix m n' K) : (fromCols A B).rank ≤ A.rank + B.rank := by
  rw [rank, range_mulVecLin_fromCols]
  exact finrank_add_le_finrank_add_finrank _ _

theorem rank_le_rank_fromCols_left (A : Matrix m n K) (B : Matrix m n' K) : A.rank ≤ (fromCols A B).rank :=
  rank_submatrix_le (fromCols A B) id Sum.inl

theorem rank_le_rank_fromCols_right (A : Matrix m n K) (B : Matrix m n' K) : B.rank ≤ (fromCols A B).rank :=
  rank_submatrix_le (fromCols A B) id Sum.inr

/-- More columns leave the rank unchanged exactly when they are combinations of the old ones. -/
theorem rank_fromCols_eq_left_iff {A : Matrix m n K} {B : Matrix m n' K} :
    (fromCols A B).rank = A.rank ↔ ∃ X : Matrix n n' K, B = A * X := by
  rw [← range_mulVecLin_le_iff, ← sup_eq_left, rank, range_mulVecLin_fromCols]
  exact ⟨fun h => (eq_of_le_of_finrank_le le_sup_left h.le).symm, fun h => by rw [h, rank]⟩

theorem rank_fromRows_le (A : Matrix m n K) (B : Matrix m' n K) : (fromRows A B).rank ≤ A.rank + B.rank := by
  have h := (fromRows A B).rank_add_finrank_ker
  rw [ker_mulVecLin_fromRows] at h
  have h' := finrank_add_finrank_le_finrank_inf_add (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin)
  rw [finrank_fintype_fun_eq_card] at h'
  have := A.rank_add_finrank_ker
  have := B.rank_add_finrank_ker
  omega

theorem rank_le_rank_fromRows_left (A : Matrix m n K) (B : Matrix m' n K) : A.rank ≤ (fromRows A B).rank :=
  rank_submatrix_le (fromRows A B) Sum.inl id

theorem rank_le_rank_fromRows_right (A : Matrix m n K) (B : Matrix m' n K) : B.rank ≤ (fromRows A B).rank :=
  rank_submatrix_le (fromRows A B) Sum.inr id

theorem rank_fromBlocks_le (A : Matrix m n K) (B : Matrix m n' K) (C : Matrix m' n K) (D : Matrix m' n' K) :
    (fromBlocks A B C D).rank ≤ A.rank + B.rank + (C.rank + D.rank) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (rank_fromRows_le _ _).trans (Nat.add_le_add (rank_fromCols_le A B) (rank_fromCols_le C D))

variable [Fintype m] [Fintype m']

/-- More rows leave the rank unchanged exactly when they are combinations of the old ones. -/
theorem rank_fromRows_eq_left_iff {A : Matrix m n K} {B : Matrix m' n K} :
    (fromRows A B).rank = A.rank ↔ ∃ X : Matrix m' m K, B = X * A := by
  rw [← rank_transpose, transpose_fromRows, ← A.rank_transpose, rank_fromCols_eq_left_iff]
  constructor <;> exact fun ⟨X, h⟩ => ⟨Xᵀ, (congrArg transpose h).trans (transpose_mul _ _)⟩

/-- A matrix whose nonzero entries lie in the rows `s` and the columns `t` has rank at most `|s| + |t|`. -/
theorem rank_le_card_add_card {A : Matrix m n K} (s : Finset m) (t : Finset n) (h : ∀ i ∉ s, ∀ j ∉ t, A i j = 0) :
    A.rank ≤ s.card + t.card := by
  classical
  have : A = (of fun i j => if i ∈ s then A i j else 0) + of fun i j => if i ∈ s then 0 else A i j := by
    ext i j
    by_cases hi : i ∈ s <;> simp [hi]
  refine ((congrArg rank this).trans_le (rank_add_le _ _)).trans (Nat.add_le_add ?_ ?_)
  · exact rank_le_card_of_row_eq_zero s fun i hi => funext fun j => ite_eq_right hi
  · exact rank_le_card_of_col_eq_zero t fun j hj i => ite_eq_left_iff.2 fun hi => h i hi j hj

/-! ## Four blocks -/

theorem rank_add_rank_le_rank_fromBlocks_zero₂₁ (A : Matrix m n K) (B : Matrix m n' K) (D : Matrix m' n' K) :
    A.rank + D.rank ≤ (fromBlocks A B 0 D).rank := by
  obtain ⟨P, Q, h⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 (Fintype.card_fin A.rank).le
  obtain ⟨P', Q', h'⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 (Fintype.card_fin D.rank).le
  refine le_of_eq_of_le (by simp) (card_le_rank_iff_exists_mul_mul_eq_one.2
    ⟨fromBlocks P 0 0 P', fromBlocks Q (-(Q * (P * B * Q'))) 0 Q', ?_⟩)
  simp [fromBlocks_multiply, ← Matrix.mul_assoc, h, h']

theorem rank_add_rank_le_rank_fromBlocks_zero₁₂ (A : Matrix m n K) (C : Matrix m' n K) (D : Matrix m' n' K) :
    A.rank + D.rank ≤ (fromBlocks A 0 C D).rank := by
  rw [← rank_transpose (fromBlocks A 0 C D), fromBlocks_transpose, transpose_zero, ← A.rank_transpose, ← D.rank_transpose]
  exact rank_add_rank_le_rank_fromBlocks_zero₂₁ _ _ _

@[simp] theorem rank_fromBlocks_zero_zero (A : Matrix m n K) (D : Matrix m' n' K) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank :=
  le_antisymm (by simpa using rank_fromBlocks_le A 0 0 D) (rank_add_rank_le_rank_fromBlocks_zero₂₁ A 0 D)

/-- **Guttman's formula**: the rank is that of an invertible corner plus that of its Schur complement. -/
theorem rank_fromBlocks_of_isUnit₁₁ [DecidableEq n] {A : Matrix n n K} (hA : IsUnit A.det) (B : Matrix n n' K)
    (C : Matrix m' n K) (D : Matrix m' n' K) : (fromBlocks A B C D).rank = Fintype.card n + (D - C * A⁻¹ * B).rank := by
  classical
  rw [← rank_eq_card_iff_det_ne_zero.2 hA.ne_zero, ← rank_fromBlocks_zero_zero]
  refine le_antisymm (rank_le_rank_iff.2 ⟨fromBlocks 1 0 (C * A⁻¹) 1, fromBlocks 1 (A⁻¹ * B) 0 1, ?_⟩)
    (rank_le_rank_iff.2 ⟨fromBlocks 1 0 (-(C * A⁻¹)) 1, fromBlocks 1 (-(A⁻¹ * B)) 0 1, ?_⟩)
  all_goals simp [fromBlocks_multiply, ← Matrix.mul_assoc, mul_nonsing_inv A hA, nonsing_inv_mul_cancel_right A _ hA,
    neg_add_eq_sub]

theorem rank_fromBlocks_of_isUnit₂₂ [DecidableEq n'] (A : Matrix m n K) (B : Matrix m n' K) (C : Matrix n' n K)
    {D : Matrix n' n' K} (hD : IsUnit D.det) : (fromBlocks A B C D).rank = Fintype.card n' + (A - B * D⁻¹ * C).rank := by
  rw [← rank_fromBlocks_of_isUnit₁₁ hD, ← fromBlocks_submatrix_sum_swap_sum_swap]
  exact rank_submatrix _ (Equiv.sumComm _ _) (Equiv.sumComm _ _)

theorem rank_blockDiagonal [Fintype ι] [DecidableEq ι] (A : ι → Matrix m n K) :
    (blockDiagonal A).rank = ∑ k, (A k).rank := by
  have mulVec (v : n × ι → K) (i k) : (blockDiagonal A *ᵥ v) (i, k) = (A k *ᵥ fun j => v (j, k)) i := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  -- The column space is the direct sum of the column spaces of the blocks.
  let f : (∀ k, LinearMap.range (A k).mulVecLin) →ₗ[K] m × ι → K := ⟨⟨fun w p => (w p.2).1 p.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective f := fun _ _ h => funext fun k => Subtype.ext (funext fun i => congrFun h (i, k))
  have : LinearMap.range (blockDiagonal A).mulVecLin = LinearMap.range f := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨fun k => ⟨_, fun j => v (j, k), rfl⟩, funext fun p => (mulVec v p.1 p.2).symm⟩
    · rintro _ ⟨w, rfl⟩
      choose v hv using fun k => LinearMap.mem_range.1 (w k).2
      exact ⟨fun p => v p.2 p.1, funext fun p => (mulVec _ p.1 p.2).trans (congrFun (hv p.2) p.1)⟩
  rw [rank, this, LinearMap.finrank_range_of_inj inj, finrank_pi_fintype]
  rfl

/-! ## Kronecker and entrywise products, and extension of the field -/

theorem rank_kronecker (A : Matrix m n K) (B : Matrix m' n' K) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  rw [show A.rank * B.rank = Fintype.card (Fin A.rank × Fin B.rank) by simp]
  refine le_antisymm (rank_le_card_iff_exists_mul.2 ?_) (card_le_rank_iff_exists_mul_mul_eq_one.2 ?_)
  · obtain ⟨P, Q, h⟩ := rank_le_iff_exists_mul.1 (le_refl A.rank)
    obtain ⟨P', Q', h'⟩ := rank_le_iff_exists_mul.1 (le_refl B.rank)
    exact ⟨P ⊗ₖ P', Q ⊗ₖ Q', by rw [← mul_kronecker_mul, ← h, ← h']⟩
  · obtain ⟨P, Q, h⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 (Fintype.card_fin A.rank).le
    obtain ⟨P', Q', h'⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 (Fintype.card_fin B.rank).le
    exact ⟨P ⊗ₖ P', Q ⊗ₖ Q', by rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, h', one_kronecker_one]⟩

theorem rank_hadamard_le (A B : Matrix m n K) : (A ⊙ B).rank ≤ A.rank * B.rank :=
  (rank_submatrix_le (A ⊗ₖ B) (fun i => (i, i)) fun j => (j, j)).trans_eq (rank_kronecker A B)

theorem rank_of_prod_le (s : Finset ι) (A : ι → Matrix m n K) :
    (of fun i j => ∏ k ∈ s, A k i j).rank ≤ ∏ k ∈ s, (A k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => exact rank_le_one_iff.2 ⟨1, 1, ext fun _ _ => (one_mul (1 : K)).symm⟩
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk]
    exact (rank_hadamard_le (A k) (of fun i j => ∏ k ∈ s, A k i j)).trans (Nat.mul_le_mul_left _ ih)

/-- The rank does not change when the field is extended. -/
@[simp] theorem rank_map (f : K →+* L) (A : Matrix m n K) : (A.map f).rank = A.rank := by
  refine le_antisymm (rank_le_iff_exists_mul.2 ?_)
    ((Fintype.card_fin _).ge.trans (card_le_rank_iff_exists_mul_mul_eq_one.2 ?_))
  · obtain ⟨P, Q, h⟩ := rank_le_iff_exists_mul.1 (le_refl A.rank)
    exact ⟨P.map f, Q.map f, by rw [← Matrix.map_mul, ← h]⟩
  · obtain ⟨P, Q, h⟩ := card_le_rank_iff_exists_mul_mul_eq_one.1 (Fintype.card_fin A.rank).le
    exact ⟨P.map f, Q.map f, by rw [← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.map_one _ f.map_zero f.map_one]⟩

/-- Specializing the entries, as by reducing integers modulo a prime or by substituting values for variables, cannot
raise the rank above that over a field that contains the ring. -/
theorem rank_map_le_rank_map {R : Type*} [CommRing R] (f : R →+* K) {g : R →+* L} (hg : Function.Injective g)
    (A : Matrix m n R) : (A.map f).rank ≤ (A.map g).rank := by
  obtain ⟨r, c, h⟩ := le_rank_iff_exists_minor.1 (le_refl (A.map f).rank)
  refine le_rank_iff_exists_minor.2 ⟨r, c, fun e => h ((f.map_det (A.submatrix r c)).symm.trans ?_)⟩
  rw [hg (((g.map_det (A.submatrix r c)).trans e).trans g.map_zero.symm), f.map_zero]

end Matrix
