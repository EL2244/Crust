import Mathlib
/-! # Lattices and their Gaussian mass (Sections 7.1 and 7.2) -/
noncomputable section
namespace LatticeGap
open Real Submodule

/-- Euclidean space of dimension `N`. -/
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)

variable {n N : ℕ}

/-- The integer combinations of the vectors `B i`. If these are linearly independent, this is a lattice of rank `n`. -/
def lattice (B : Fin n → Space N) : Submodule ℤ (Space N) := span ℤ (Set.range B)

/-- The minimum distance `λ₁`: the least distance between two distinct points of the lattice, and 0 in rank 0. -/
def minDist (L : Submodule ℤ (Space N)) : ℝ := Set.infsep (L : Set (Space N))

/-- The dual lattice `L*`: the vectors in the span of `L` whose inner products with all of `L` are integers. -/
def dual (L : Submodule ℤ (Space N)) : Submodule ℤ (Space N) :=
  (span ℝ (L : Set (Space N))).restrictScalars ℤ ⊓ LinearMap.BilinForm.dualSubmodule (innerₗ (Space N)) L

/-- The Gaussian function `ρₛ` of width `s`. -/
def rho (s : ℝ) (v : Space N) : ℝ := exp (-π * ‖v‖ ^ 2 / s ^ 2)

/-- The mass `ρₛ(S)` of a subset of a lattice. -/
def mass (s : ℝ) (S : Set (Space N)) : ℝ := ∑' v : S, rho s v.val

end LatticeGap
