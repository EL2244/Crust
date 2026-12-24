import Mathlib

/-! # Real and complex matrices: norms, eigenvalues and singular values

Throughout, `𝕜` is `ℝ` or `ℂ`. Mathlib selects a norm or an order on matrices by opening a scope. The short names
below let one statement speak of several at once. -/

noncomputable section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-! ## Norms -/

/-- The Euclidean length of a vector. (For a plain function, `‖v‖` is its largest entry in absolute value.) -/
@[irreducible] def l2Norm (v : n → 𝕜) : ℝ := ‖WithLp.toLp 2 v‖

open scoped Classical Norms.L2Operator in
/-- The operator (spectral) norm: the least `c ≥ 0` such that `A` stretches no vector by more than the factor `c`. -/
@[irreducible] def opNorm (A : Matrix m n 𝕜) : ℝ := ‖A‖

open scoped Norms.Frobenius in
/-- The Frobenius (Hilbert-Schmidt) norm. -/
@[irreducible] def frobeniusNorm (A : Matrix m n 𝕜) : ℝ := ‖A‖

/-! ## Orthogonal projections

These are Mathlib's `IsStarProjection`, here spelled out for matrices. -/

theorem _root_.IsStarProjection.isHermitian {P : Matrix n n 𝕜} (hP : IsStarProjection P) : P.IsHermitian :=
  hP.isSelfAdjoint

theorem _root_.IsStarProjection.mul_self {P : Matrix n n 𝕜} (hP : IsStarProjection P) : P * P = P :=
  hP.isIdempotentElem

theorem _root_.IsStarProjection.of_isHermitian {P : Matrix n n 𝕜} (h₁ : P.IsHermitian) (h₂ : P * P = P) :
    IsStarProjection P := ⟨h₂, h₁⟩

/-! ## Hermitian matrices -/

variable [DecidableEq n]

/-- `A = U D Uᴴ`, where `U` is unitary and `D` is the diagonal matrix with the real entries `d`. -/
def IsDiagonalization (A U : Matrix n n 𝕜) (d : n → ℝ) : Prop :=
  U ∈ unitaryGroup n 𝕜 ∧ A = U * diagonal (fun i => (d i : 𝕜)) * Uᴴ

/-- A unitary matrix whose columns are eigenvectors of `A`, for the eigenvalues `hA.eigenvalues`. -/
def IsHermitian.eigenvectors {A : Matrix n n 𝕜} (hA : A.IsHermitian) : Matrix n n 𝕜 := hA.eigenvectorUnitary

open scoped Classical in
/-- The eigenvalues of the Hermitian matrix `A` in decreasing order, followed by zeros. The largest has `k = 0`.
All values are `0` if `A` is not Hermitian. -/
def nthEigenvalue (A : Matrix n n 𝕜) (k : ℕ) : ℝ :=
  if h : A.IsHermitian ∧ k < Fintype.card n then h.1.eigenvalues₀ ⟨k, h.2⟩ else 0

open scoped MatrixOrder in
/-- The square root of a positive semidefinite matrix. It is `0` for any other matrix. -/
protected def sqrt (A : Matrix n n 𝕜) : Matrix n n 𝕜 := CFC.sqrt A

/-! ## Singular values, of any matrix -/

/-- The singular values of `A`, one for each column and in no particular order. -/
def singularValues (A : Matrix m n 𝕜) (j : n) : ℝ := √((isHermitian_conjTranspose_mul_self A).eigenvalues j)

/-- The singular values of `A` in decreasing order, followed by zeros. The largest has `k = 0`. -/
def nthSingularValue (A : Matrix m n 𝕜) (k : ℕ) : ℝ := (toEuclideanLin A).singularValues k

/-- The trace (nuclear) norm: the sum of the singular values. -/
def traceNorm (A : Matrix m n 𝕜) : ℝ := ∑ j, A.singularValues j

/-- The Schatten `p`-norm, for `p ≥ 1`. -/
def schattenNorm (A : Matrix m n 𝕜) (p : ℝ) : ℝ := (∑ j, A.singularValues j ^ p) ^ (1 / p)

end Matrix
