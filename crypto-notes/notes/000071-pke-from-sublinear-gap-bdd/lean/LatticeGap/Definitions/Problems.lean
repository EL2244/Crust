import LatticeGap.Definitions.Lattices
import LatticeGap.Definitions.Algorithms
/-! # The lattice problems (Definition 7.1 and Section 11.5) -/
noncomputable section
namespace LatticeGap
open Complexity

variable {N : ℕ}

/-- An integer vector, written in binary, as a point of Euclidean space. -/
def toReal (y : Fin N → Binary ℤ) : Space N := .toLp 2 fun j => (y j).val

/-- A basis of an integer lattice: `rank` linearly independent vectors of `ℤ ^ dim`. -/
structure IntBasis where
  rank : ℕ
  dim : ℕ
  vector : Fin rank → Fin dim → Binary ℤ
  independent : LinearIndependent ℝ fun i => toReal (vector i)

instance : Coded IntBasis :=
  .comap (fun B => (⟨B.rank, B.dim, B.vector⟩ : Σ r N, Fin r → Fin N → Binary ℤ))
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- The lattice that a basis generates. -/
def IntBasis.lattice (B : IntBasis) : Submodule ℤ (Space B.dim) := LatticeGap.lattice fun i => toReal (B.vector i)

/-- A basis of a lattice and a rational point. -/
structure Target where
  basis : IntBasis
  point : Fin basis.dim → Binary ℚ

instance : Coded Target :=
  .comap (fun t => (⟨t.basis, t.point⟩ : Σ B : IntBasis, Fin B.dim → Binary ℚ)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

namespace Target
variable (t : Target)

/-- The target as a point of Euclidean space. -/
def position : Space t.basis.dim := .toLp 2 fun j => (t.point j).val

/-- The target is within distance `d` of the lattice. -/
def IsWithin (d : ℝ) : Prop := ∃ y ∈ t.basis.lattice, dist t.position y ≤ d

/-- `y` is a point of the lattice that is closest to the target. -/
def IsClosest (y : Fin t.basis.dim → Binary ℤ) : Prop :=
  toReal y ∈ t.basis.lattice ∧ ∀ v ∈ t.basis.lattice, dist t.position (toReal y) ≤ dist t.position v

/-- The target and the radius `d` form an instance of bounded-distance decoding, `BDD(n, γ)`. -/
def IsBDD (d : ℚ) (n : ℕ) (γ : ℝ) : Prop :=
  t.basis.rank ≤ n ∧ 0 < d ∧ t.IsWithin d ∧ γ * d ≤ minDist t.basis.lattice

end Target

/-- `u` is a shortest nonzero vector of the lattice. -/
def IsShortest (L : Submodule ℤ (Space N)) (u : Space N) : Prop := u ∈ L ∧ u ≠ 0 ∧ ‖u‖ = minDist L

/-- Every lattice vector that is not parallel to a certain shortest vector is more than `γ` times longer than it. -/
def HasUniqueShortest (L : Submodule ℤ (Space N)) (γ : ℝ) : Prop :=
  ∃ u, IsShortest L u ∧ ∀ v ∈ L, v ∉ ℝ ∙ u → γ * ‖u‖ < ‖v‖

/-- `BDD(n, γ n)` can be solved in probabilistic polynomial time, for infinitely many `n`. -/
def BDDIsEasy (γ : ℕ → ℝ) : Prop :=
  OftenSolvable (fun n (x : Target × Binary ℚ) => x.1.IsBDD x.2.val n (γ n)) fun x => x.1.IsClosest

/-- The same for decoding to distance `λ₁ / γ n` in rank `n`, when no radius is given. -/
def DecodingIsEasy (γ : ℕ → ℝ) : Prop :=
  OftenSolvable (fun n (t : Target) => t.basis.rank = n ∧ t.IsWithin (minDist t.basis.lattice / γ n)) Target.IsClosest

/-- The same for the unique shortest vector problem with the factor `γ n`. -/
def UniqueSVPIsEasy (γ : ℕ → ℝ) : Prop :=
  OftenSolvable (fun n (B : IntBasis) => B.rank = n ∧ HasUniqueShortest B.lattice (γ n))
    fun B (u : Fin B.dim → Binary ℤ) => IsShortest B.lattice (toReal u)

/-- The same for `GapSVP`: given a basis and `d`, to tell `λ₁ ≤ d` from `λ₁ > γ n * d`. -/
def GapSVPIsEasy (γ : ℕ → ℝ) : Prop :=
  OftenSolvable
    (fun n (x : IntBasis × Binary ℚ) =>
      x.1.rank = n ∧ (minDist x.1.lattice ≤ x.2.val ∨ γ n * x.2.val < minDist x.1.lattice))
    fun x (answer : Bool) => answer = true ↔ minDist x.1.lattice ≤ x.2.val

end LatticeGap
