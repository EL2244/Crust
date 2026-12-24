import TensorIsomorphism.Forms.Algebra

/-! # The coefficients of a `Form` describe the usual matrices and quadratic forms -/

noncomputable section
namespace TensorIsomorphism.Sanity
open Matrix Form

variable {F : GF} {τ : FormType} {u v : ℕ}

/-! ## Matrices -/

private theorem matrix_ofMatrix (ne : τ ≠ .quadratic) {A : Mat F v v} (fits : Fits τ A) :
    (ofMatrix τ A).matrix = A := by
  obtain ⟨K, -, zero, eq⟩ := fits.matrix_ofMatrix
  rw [eq, zero ne, add_zero]

private theorem bijOn_matrix (ne : τ ≠ .quadratic) : Set.BijOn (Form.matrix : Form F τ v → _) .univ {A | Fits τ A} :=
  ⟨fun f _ => f.fits_matrix, (Function.LeftInverse.injective ofMatrix_matrix).injOn,
    fun _ h => ⟨_, trivial, matrix_ofMatrix ne h⟩⟩

theorem alternating_matrices : Set.BijOn (Form.matrix : Form F .alternating v → _) .univ {A | A.toBilin'.IsAlt} := by
  simp only [← isAlt_iff_toBilin']
  exact bijOn_matrix nofun

theorem symmetric_matrices : Set.BijOn (Form.matrix : Form F .symmetric v → _) .univ {A | A.IsSymm} :=
  bijOn_matrix nofun

theorem matrix_subst (ne : τ ≠ .quadratic) (Q : Mat F u v) (f : Form F τ v) : (f.subst Q).matrix = Q * f.matrix * Qᵀ :=
  matrix_ofMatrix ne (f.fits_matrix.sandwich Q)

/-! ## Polynomials -/

/-- The quadratic form `x ↦ x A xᵀ` of a polynomial with the matrix `A`. -/
def quadraticForm (f : Form F .quadratic v) : QuadraticForm F (Fin v → F) := f.matrix.toQuadraticForm'

theorem quadraticForm_apply (f : Form F .quadratic v) (x : Fin v → F) : quadraticForm f x = x ⬝ᵥ f.matrix *ᵥ x :=
  toLinearMap₂'_apply' f.matrix x x

theorem quadraticForm_ofMatrix (A : Mat F v v) (x : Fin v → F) :
    quadraticForm (ofMatrix .quadratic A) x = x ⬝ᵥ A *ᵥ x := by
  obtain ⟨K, alternating, -, eq⟩ := Fits.matrix_ofMatrix (τ := .quadratic) (A := A) trivial
  rw [quadraticForm_apply, eq, add_mulVec, dotProduct_add, isAlt_iff.1 alternating, add_zero]

/-- Every quadratic form has exactly one list of coefficients, even over the field with two elements. -/
theorem quadratic_forms : Function.Bijective (quadraticForm : Form F .quadratic v → _) := by
  refine ⟨fun f g same => ?_, fun Q => ?_⟩
  · have alternating : (f.matrix - g.matrix).IsAlt := isAlt_iff.2 fun x => by
      rw [sub_mulVec, dotProduct_sub, ← quadraticForm_apply, same, quadraticForm_apply, sub_self]
    simpa using ofMatrix_add_of_isAlt (τ := .quadratic) alternating (absurd rfl) g.matrix
  · obtain ⟨B, rfl⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
    obtain ⟨A, rfl⟩ := (toLinearMap₂' F).surjective B
    exact ⟨ofMatrix _ A, QuadraticMap.ext fun x => (quadraticForm_ofMatrix A x).trans (toLinearMap₂'_apply' ..).symm⟩

theorem quadraticForm_subst (Q : Mat F u v) (f : Form F .quadratic v) :
    quadraticForm (f.subst Q) = (quadraticForm f).comp Q.vecMulLinear := by
  ext x
  rw [subst, quadraticForm_ofMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  exact (quadraticForm_apply ..).symm

theorem bilinear_eq_polar (f : Form F .quadratic v) (x y : Fin v → F) :
    x ⬝ᵥ f.bilinear *ᵥ y = QuadraticMap.polar (quadraticForm f) x y := by
  have swap : x ⬝ᵥ f.matrixᵀ *ᵥ y = y ⬝ᵥ f.matrix *ᵥ x := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [bilinear, ite_true, QuadraticMap.polar, quadraticForm_apply, add_mulVec, mulVec_add, dotProduct_add,
    add_dotProduct, swap]
  ring

end TensorIsomorphism.Sanity
