import LatticeGap.Problems.Basic
import LatticeGap.LatticeAlgorithms.Gram
import Shared.LinearAlgebra.Determinant
/-! # Projecting onto the span of a basis, and testing membership in the lattice -/
noncomputable section
namespace LatticeGap
open Complexity Finset Matrix

namespace IntBasis
variable (B : IntBasis)

/-- The basis vectors, as the rows of a rational matrix. -/
def matrix : Matrix (Fin B.rank) (Fin B.dim) ℚ := .of fun i j => (B.vector i j).val

theorem isUnit_det : IsUnit (B.matrix * B.matrixᵀ).det := isUnit_iff_ne_zero.2 fun singular => by
  obtain ⟨z, hz, zero⟩ := exists_mulVec_eq_zero_iff.2 singular
  have combination : z ᵥ* B.matrix = 0 := dotProduct_self_eq_zero.1 <| by
    rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, zero, dotProduct_zero]
  refine hz (funext fun i => Rat.cast_eq_zero.1 <|
    Fintype.linearIndependent_iff.1 B.independent (fun i => z i) (PiLp.ext fun j => ?_) i)
  simpa [vecMul, dotProduct, matrix] using congrArg (fun v => (v j : ℝ)) combination

/-- The dual basis, as the rows of a matrix. -/
def dualBasis : Matrix (Fin B.rank) (Fin B.dim) ℚ := (B.matrix * B.matrixᵀ)⁻¹ * B.matrix

theorem dualBasis_mul : B.dualBasis * B.matrixᵀ = 1 := by
  rw [dualBasis, Matrix.mul_assoc, nonsing_inv_mul _ B.isUnit_det]

/-- The orthogonal projection onto the span of the basis. -/
def projector : Matrix (Fin B.dim) (Fin B.dim) ℚ := B.matrixᵀ * B.dualBasis

theorem sum_projector_sq : ∑ j, ∑ k, B.projector j k ^ 2 = B.rank := by
  have square : B.projectorᵀ * B.projector = B.projectorᵀ := by
    rw [projector, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc B.matrix]
    congr 1
    rw [dualBasis, ← Matrix.mul_assoc, mul_nonsing_inv _ B.isUnit_det, Matrix.one_mul]
  calc _ = (B.projectorᵀ * B.projector).trace := by rw [sum_comm]; simp [trace, Matrix.mul_apply, sq]
    _ = _ := by rw [square, trace_transpose, projector, trace_mul_comm, dualBasis_mul]; simp

/-- The coordinates of the projection of an integer vector. -/
def coordinates (x : Fin B.dim → ℤ) (i : Fin B.rank) : ℚ := ∑ j, B.dualBasis i j * x j

/-- The projection of an integer vector. -/
def project (x : Fin B.dim → ℤ) (j : Fin B.dim) : ℚ := ∑ i, (B.vector i j).val * B.coordinates x i

theorem project_eq (x : Fin B.dim → ℤ) (j : Fin B.dim) : B.project x j = ∑ k, B.projector j k * x k :=
  congrFun (mulVec_mulVec (fun k => (x k : ℚ)) B.matrixᵀ B.dualBasis) j

theorem coordinates_point (z : Fin B.rank → ℤ) (i : Fin B.rank) :
    B.coordinates (fun j => (B.point z j).val) i = z i := by
  have := congrFun (mulVec_mulVec (fun i => (z i : ℚ)) B.dualBasis B.matrixᵀ) i
  rw [dualBasis_mul, one_mulVec] at this
  simpa [mulVec, dotProduct, coordinates, point, matrix, mul_comm] using this

theorem coordinates_add_point (x : Fin B.dim → ℤ) (z : Fin B.rank → ℤ) (i : Fin B.rank) :
    B.coordinates (x + fun j => (B.point z j).val) i = B.coordinates x i + z i := by
  rw [← B.coordinates_point z]
  simp [coordinates, mul_add, sum_add_distrib]

theorem project_add_point (x : Fin B.dim → ℤ) (z : Fin B.rank → ℤ) (j : Fin B.dim) :
    B.project (x + fun j => (B.point z j).val) j = B.project x j + (B.point z j).val := by
  simp only [project, coordinates_add_point, mul_add, sum_add_distrib]
  simp [point, mul_comm]

theorem toReal_mem_lattice {y : Fin B.dim → Binary ℤ} :
    toReal y ∈ B.lattice ↔ y = B.point fun i => ⌊B.coordinates (fun j => (y j).val) i⌋ := by
  refine ⟨fun mem => ?_, fun h => h ▸ B.point_mem _⟩
  obtain ⟨z, h⟩ := mem_lattice.1 mem
  obtain rfl := toReal_injective h
  simp [coordinates_point]

end IntBasis

variable {α : Type} {e : α → Tree} {B : α → IntBasis}

@[ptime] theorem btime_dualBasis {i : ∀ a, Fin (B a).rank} {j : ∀ a, Fin (B a).dim} (hB : PTime e B) (hi : PTime e i)
    (hj : PTime e j) : BTime e fun a => (B a).dualBasis (i a) (j a) := by
  have inverse : BTime (ext e fun a => Fin (B a).rank) fun p => ((B p.1).matrix * (B p.1).matrixᵀ)⁻¹ (i p.1) p.2 :=
    btime_inv (by polytime) (by simp only [Matrix.mul_apply, transpose_apply, IntBasis.matrix, of_apply]; polytime)
      hi.weaken .var
  exact BTime.sumRat (f := fun a k => ((B a).matrix * (B a).matrixᵀ)⁻¹ (i a) k * ((B a).vector k (j a)).val)
    (s := fun _ => univ) (by polytime) (inverse.mulRat (by polytime))

@[ptime] theorem ptime_point {z : ∀ a, Fin (B a).rank → ℤ} (hB : PTime e B)
    (hz : BTime (ext e fun a => Fin (B a).rank) fun p => z p.1 p.2) : PTime e fun a => (B a).point (z a) := by
  unfold IntBasis.point
  polytime

theorem pdec_mem_lattice {y : ∀ a, Fin (B a).dim → Binary ℤ} (hB : PTime e B) (hy : PTime e y) :
    PDec e fun a => toReal (y a) ∈ (B a).lattice := by
  simp only [IntBasis.toReal_mem_lattice]
  polytime

end LatticeGap
