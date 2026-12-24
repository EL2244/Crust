import List123.Definitions

/-!
# The running example

The calculations of Section 2 for the triangle. Nothing else depends on them.
-/

namespace List123

/-- The matrix of the forms `y₁ - y₂`, `y₂ - y₃` and `y₃ - y₁`. -/
def triangle : Matrix (Fin 3) (Fin 3) ℚ := !![1, -1, 0; 0, 1, -1; -1, 0, 1]

/-- The terms cancel in the permanent and in the determinant. So a split may need both of its blocks. -/
theorem triangle_cancels : HasNonzeroDiagonal triangle ∧ triangle.permanent = 0 ∧ triangle.det = 0 :=
  ⟨⟨1, by decide +kernel⟩, by decide +kernel⟩

/-- **Figure 1.** With every row and column written twice, the matrix splits into a block with determinant `1` and a block with
permanent `-2`. The second contains a nonzero permanent with each row once, which belongs to the monomial `y₂ y₃²`. -/
theorem triangle_written_twice : (triangle.submatrix ![0, 1] ![0, 1]).det = 1 ∧
    (triangle.submatrix ![2, 0, 1, 2] ![2, 0, 1, 2]).permanent = -2 ∧ (triangle.submatrix id ![2, 1, 2]).permanent = 2 := by
  decide +kernel

end List123
