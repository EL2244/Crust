import Shared.LinearAlgebra.Forms
import TensorIsomorphism.Tensors.Moves

/-!
# Forms and changes of variables

A change of variables acts on the matrix of a form as `A ↦ Q A Qᵀ`. For polynomials this holds only up to an alternating
matrix, which changes neither the polynomial nor its bilinear form. That is the one difference between the three types.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Matrix

variable {F : GF} {τ : FormType} {u v w : ℕ}

theorem FormType.lt_gain {i j : ℕ} : i < τ.gain j ↔ i < j ∨ i = j ∧ τ ≠ .alternating := by
  unfold FormType.gain
  split_ifs with h <;> simp [h, Nat.le_iff_lt_or_eq]

theorem FormType.le_gain (τ : FormType) (v : ℕ) : v ≤ τ.gain v := by unfold FormType.gain; split_ifs <;> omega
theorem FormType.gain_le (τ : FormType) (v : ℕ) : τ.gain v ≤ v + 1 := by unfold FormType.gain; split_ifs <;> omega

namespace Form

/-! ## Forms and matrices -/

theorem orZero_ofMatrix (A : Mat F v v) (i j : Fin v) : orZero (ofMatrix τ A j) i =
    if i.val < τ.gain j then if τ = .quadratic ∧ i ≠ j then A i j + A j i else A i j else 0 := by
  by_cases h : i.val < τ.gain j
  · rw [orZero_of_lt _ h, ite_eq_left h]
    exact orZero_val _ i
  · rw [orZero_of_le _ (not_lt.1 h), ite_eq_right h]

@[simp] theorem ofMatrix_matrix (f : Form F τ v) : ofMatrix τ f.matrix = f := by
  funext j ⟨i, h⟩
  have le := τ.gain_le j
  obtain ⟨i, rfl⟩ : ∃ i' : Fin v, i'.val = i := ⟨⟨i, by omega⟩, rfl⟩
  rw [← orZero_of_lt (f j) h, ← orZero_of_lt (ofMatrix τ f.matrix j) h, orZero_ofMatrix, ite_eq_left h]
  rcases (Fin.le_def.2 (by omega) : i ≤ j).eq_or_lt with rfl | lt
  · simp [Form.matrix]
  · cases τ <;> simp [Form.matrix, lt.le, lt.not_ge]

/-- The matrix is one of those that stand for a form of the type `τ`. -/
def Fits : FormType → Mat F v v → Prop
  | .alternating, A => A.IsAlt
  | .symmetric, A => A.IsSymm
  | .quadratic, _ => True

theorem fits_matrix (f : Form F τ v) : Fits τ f.matrix := by
  cases τ
  · have diagonal (i : Fin v) : orZero (f i) i = 0 := orZero_of_le _ le_rfl
    refine ⟨fun i j => ?_, fun i => (ite_eq_left le_rfl).trans (diagonal i)⟩
    rcases lt_trichotomy i j with h | rfl | h
    exacts [by simp [Form.matrix, h.le, h.not_ge], by simp [Form.matrix, diagonal],
      by simp [Form.matrix, h.le, h.not_ge]]
  · refine Matrix.ext fun i j => ?_
    rcases lt_trichotomy i j with h | rfl | h
    exacts [by simp [Form.matrix, h.le, h.not_ge], rfl, by simp [Form.matrix, h.le, h.not_ge]]
  · trivial

theorem isAlt_sandwich {A : Mat F v v} (h : A.IsAlt) (Q : Mat F u v) : (Q * A * Qᵀ).IsAlt := isAlt_iff.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, isAlt_iff.1 h]

theorem Fits.sandwich {A : Mat F v v} (h : Fits τ A) (Q : Mat F u v) : Fits τ (Q * A * Qᵀ) := by
  cases τ
  · exact isAlt_sandwich h Q
  · show _ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, show Aᵀ = A from h, Matrix.mul_assoc]
  · trivial

/-- Reading a matrix as a form loses nothing, except for an alternating part in the case of a polynomial. -/
theorem Fits.matrix_ofMatrix {A : Mat F v v} (h : Fits τ A) :
    ∃ K : Mat F v v, K.IsAlt ∧ (τ ≠ .quadratic → K = 0) ∧ (ofMatrix τ A).matrix = A + K := by
  let below : Mat F v v := of fun i j => if τ = .quadratic ∧ i < j then A j i else 0
  refine ⟨below - belowᵀ, isAlt_sub_transpose _, fun ne => Matrix.ext fun _ _ => by simp [below, ne],
    Matrix.ext fun i j => ?_⟩
  rcases lt_trichotomy i j with lt | rfl | lt
  · cases τ <;> simp [Form.matrix, below, orZero_ofMatrix, FormType.lt_gain, lt, lt.le, lt.ne, lt.not_gt]
  · cases τ <;> simp [Form.matrix, below, orZero_ofMatrix, FormType.lt_gain]
    exact (h.diag i).symm
  · cases τ <;> simp [Form.matrix, below, orZero_ofMatrix, FormType.lt_gain, lt, lt.not_ge, lt.not_gt]
    exacts [(h.skew j i).symm, congrFun (congrFun h i) j]

/-- The map `ofMatrix` is linear. -/
def ofMatrixₗ (τ : FormType) : Mat F v v →ₗ[F] Form F τ v where
  toFun := ofMatrix τ
  map_add' A B := by
    funext j i
    simp only [ofMatrix, orZero, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' c A := by
    funext j i
    simp only [ofMatrix, orZero, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The map `matrix` is linear. -/
def matrixₗ : Form F τ v →ₗ[F] Mat F v v where
  toFun := Form.matrix
  map_add' f g := by
    ext i j
    cases τ <;> simp only [Form.matrix, orZero, of_apply, Pi.add_apply, Matrix.add_apply] <;> split_ifs <;> ring
  map_smul' c f := by
    ext i j
    cases τ <;>
      simp only [Form.matrix, orZero, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
      split_ifs <;> ring

theorem ofMatrix_add_of_isAlt {K : Mat F v v} (h : K.IsAlt) (zero : τ ≠ .quadratic → K = 0) (A : Mat F v v) :
    ofMatrix τ (A + K) = ofMatrix τ A := by
  by_cases quadratic : τ = .quadratic
  · refine funext fun j => funext fun i => congrArg (orZero · _) (funext fun i => ?_)
    by_cases same : i = j
    · simp [same, h.diag]
    · simp only [quadratic, same, ne_eq, not_false_eq_true, and_self, ite_true, Matrix.add_apply, h.skew i j]
      ring
  · rw [zero quadratic, add_zero]

/-! ## Changes of variables -/

def substₗ (Q : Mat F u v) : Form F τ v →ₗ[F] Form F τ u := ofMatrixₗ τ ∘ₗ sandwich Q Qᵀ ∘ₗ matrixₗ

@[simp] theorem substₗ_apply (Q : Mat F u v) (f : Form F τ v) : substₗ Q f = f.subst Q := rfl

@[simp] theorem subst_one (f : Form F τ v) : f.subst 1 = f := by simp [subst]

theorem subst_subst (P : Mat F w u) (Q : Mat F u v) (f : Form F τ v) : (f.subst Q).subst P = f.subst (P * Q) := by
  obtain ⟨K, alternating, zero, eq⟩ := (f.fits_matrix.sandwich Q).matrix_ofMatrix
  rw [subst, subst, eq, Matrix.mul_add, Matrix.add_mul,
    ofMatrix_add_of_isAlt (isAlt_sandwich alternating P) fun h => by simp [zero h]]
  simp only [subst, transpose_mul, Matrix.mul_assoc]

/-! ## The bilinear form -/

def bilinearₗ : Form F τ v →ₗ[F] Mat F v v where
  toFun := bilinear
  map_add' f g := by
    simp only [bilinear, show (f + g).matrix = f.matrix + g.matrix from map_add matrixₗ f g, transpose_add]
    split_ifs
    exacts [add_add_add_comm .., rfl]
  map_smul' c f := by
    simp [bilinear, show (c • f).matrix = c • f.matrix from map_smul matrixₗ c f]

@[simp] theorem bilinearₗ_apply (f : Form F τ v) : bilinearₗ f = f.bilinear := rfl

theorem bilinear_subst (Q : Mat F u v) (f : Form F τ v) : (f.subst Q).bilinear = Q * f.bilinear * Qᵀ := by
  obtain ⟨K, alternating, zero, eq⟩ := (f.fits_matrix.sandwich Q).matrix_ofMatrix
  rw [bilinear, bilinear, subst, eq]
  split_ifs with quadratic
  · rw [transpose_add, alternating.transpose_eq, add_add_add_comm, add_neg_cancel, add_zero]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  · rw [zero quadratic, add_zero]

/-- Above the diagonal, the bilinear form shows the coefficients. -/
theorem bilinear_apply_of_lt (f : Form F τ v) {i j : Fin v} (lt : i < j) : f.bilinear i j = orZero (f j) i := by
  cases τ <;> simp [bilinear, Form.matrix, lt.le, lt.not_ge]

end Form
end TensorIsomorphism
