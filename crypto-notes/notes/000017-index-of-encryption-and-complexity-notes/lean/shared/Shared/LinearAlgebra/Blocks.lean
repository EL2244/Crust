import Shared.LinearAlgebra.Definitions.Matrices

/-! # Stacked matrices and entrywise products

Further rules of calculation for `fromRows`, `fromCols` and `⊙`. -/

namespace Matrix

variable {m m' n n' R R' : Type*}

section Entries

variable (A A₁ : Matrix m n R) (B B₁ : Matrix m' n R) (C C₁ : Matrix m n' R)

@[simp] theorem fromRows_submatrix_inl : (fromRows A B).submatrix .inl id = A := rfl

@[simp] theorem fromRows_submatrix_inr : (fromRows A B).submatrix .inr id = B := rfl

@[simp] theorem fromCols_submatrix_inl : (fromCols A C).submatrix id .inl = A := rfl

@[simp] theorem fromCols_submatrix_inr : (fromCols A C).submatrix id .inr = C := rfl

@[simp] theorem fromRows_submatrix_self (M : Matrix (m ⊕ m') n R) :
    fromRows (M.submatrix .inl id) (M.submatrix .inr id) = M := fromRows_toRows M

@[simp] theorem fromCols_submatrix_self (M : Matrix m (n ⊕ n') R) :
    fromCols (M.submatrix id .inl) (M.submatrix id .inr) = M := fromCols_toCols M

theorem fromRows_add [Add R] : fromRows A B + fromRows A₁ B₁ = fromRows (A + A₁) (B + B₁) := by ext (i | i) j <;> rfl

theorem fromCols_add [Add R] : fromCols A C + fromCols A₁ C₁ = fromCols (A + A₁) (C + C₁) := by ext i (j | j) <;> rfl

theorem fromRows_sub [Sub R] : fromRows A B - fromRows A₁ B₁ = fromRows (A - A₁) (B - B₁) := by ext (i | i) j <;> rfl

theorem fromCols_sub [Sub R] : fromCols A C - fromCols A₁ C₁ = fromCols (A - A₁) (C - C₁) := by ext i (j | j) <;> rfl

theorem fromRows_smul [SMul R' R] (c : R') : c • fromRows A B = fromRows (c • A) (c • B) := by ext (i | i) j <;> rfl

theorem fromCols_smul [SMul R' R] (c : R') : c • fromCols A C = fromCols (c • A) (c • C) := by ext i (j | j) <;> rfl

end Entries

/-- The columns of two matrices side by side span the sum of the two column spaces. -/
theorem range_mulVecLin_fromCols [CommSemiring R] [Fintype n] [Fintype n'] (A : Matrix m n R) (C : Matrix m n' R) :
    LinearMap.range (fromCols A C).mulVecLin = LinearMap.range A.mulVecLin ⊔ LinearMap.range C.mulVecLin := by
  ext w
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, (fromCols_mulVec A C v).symm⟩
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨Sum.elim u v, fromCols_mulVec_sumElim A C u v⟩

/-- The kernel of a stack of two matrices is the intersection of their kernels. -/
theorem ker_mulVecLin_fromRows [CommSemiring R] [Fintype n] (A : Matrix m n R) (B : Matrix m' n R) :
    LinearMap.ker (fromRows A B).mulVecLin = LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
  ext v
  simp [funext_iff]

/-! ## The entrywise product -/

theorem vecMulVec_hadamard_vecMulVec [CommSemigroup R] (u u' : m → R) (v v' : n → R) :
    vecMulVec u v ⊙ vecMulVec u' v' = vecMulVec (u * u') (v * v') := ext fun _ _ => mul_mul_mul_comm _ _ _ _

open scoped Kronecker in
theorem hadamard_eq_submatrix_kronecker [Mul R] (A B : Matrix m n R) :
    A ⊙ B = (A ⊗ₖ B).submatrix (fun i => (i, i)) fun j => (j, j) := rfl

end Matrix
