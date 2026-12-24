import FourSphere.Definitions.Complexes

/-!
# Knotted 2-spheres in the 4-sphere

As in the paper, an algorithm receives a 2-knot as a subcomplex of a subdivision of the boundary of the 5-simplex.
-/
noncomputable section

namespace FourSphere

/-- A complex with a subcomplex, and with a position for each vertex. The `i`th coordinate of the vertex `v` is the
rational number `numerators[v][i] / denominator`. -/
structure PlacedPair where
  complex : SimplicialComplex
  subcomplex : SimplicialComplex
  numerators : List (List ℕ)
  denominator : ℕ

namespace PlacedPair

variable (P : PlacedPair)

/-- What an algorithm reads or writes. -/
def data : Finset (Finset ℕ) × Finset (Finset ℕ) × List (List ℕ) × ℕ :=
  (P.complex.faces, P.subcomplex.faces, P.numerators, P.denominator)

/-- The linear map that takes each vertex to its position. -/
def place (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ v ∈ Finset.range P.numerators.length, x v * (((P.numerators.getD v []).getD i 0 : ℕ) / P.denominator)

/-- The set that the subcomplex occupies. -/
def knot : Set (ℕ → ℝ) := P.place '' P.subcomplex.space

/-- The complement of that set in `S⁴`. Its fundamental group is the *group* of the knot. -/
def complement : Set (ℕ → ℝ) := standardSphere 4 \ P.knot

/-- The complex is a subdivision of the boundary of the 5-simplex, and the subcomplex is a locally flat PL 2-sphere. -/
structure IsTwoKnot : Prop where
  subdivides : Set.BijOn P.place P.complex.space (standardSphere 4)
  subset : P.subcomplex.faces ⊆ P.complex.faces
  sphere : PLHomeomorphic P.knot (standardSphere 2)
  locallyFlat : ∀ x ∈ P.knot, ∃ χ : R 4 → ℕ → ℝ, IsChart χ (standardSphere 4) ∧ χ 0 = x ∧
    ∀ y ∈ Metric.ball 0 1, χ y ∈ P.knot ↔ y 2 = 0 ∧ y 3 = 0

/-- The knot is **unknotted** if it bounds a flat 3-ball: in some chart it is the boundary of a 3-dimensional cube. -/
def IsUnknotted : Prop :=
  ∃ χ : R 4 → ℕ → ℝ, IsChart χ (standardSphere 4) ∧ P.knot = χ '' {y | y 3 = 0 ∧ ‖y‖ = 1 / 2}

/-- The knot **bounds a locally flat PL 3-ball** `B`: about each point of `B` there is a chart in which `B` is the part `y₂ ≥ c`
of the hyperplane `y₃ = 0`, and the knot is its edge `y₂ = c`. The edge misses the chart if `c ≤ -1`. -/
def BoundsBall : Prop :=
  ∃ (f : R 3 → ℕ → ℝ) (B : Set (ℕ → ℝ)), IsPLHomeomorphism f (Metric.closedBall 0 1) B ∧ f '' Metric.sphere 0 1 = P.knot ∧
    ∀ x ∈ B, ∃ (χ : R 4 → ℕ → ℝ) (c : ℝ), IsChart χ (standardSphere 4) ∧ χ 0 = x ∧
      ∀ y ∈ Metric.ball 0 1, (χ y ∈ B ↔ c ≤ y 2 ∧ y 3 = 0) ∧ (χ y ∈ P.knot ↔ y 2 = c ∧ y 3 = 0)

end PlacedPair

/-- **A 2-knot.** -/
abbrev TwoKnot : Type := {P : PlacedPair // P.IsTwoKnot}

end FourSphere
