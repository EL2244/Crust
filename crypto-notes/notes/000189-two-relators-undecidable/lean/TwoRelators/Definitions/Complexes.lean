import Mathlib

/-! # Finite simplicial complexes, their realizations and their homology -/

noncomputable section

namespace TwoRelators

/-- A finite simplicial complex whose vertices are numbers. Its faces are finitely many nonempty finite sets, and every
nonempty subset of a face is a face. -/
@[ext] structure FiniteComplex : Type extends PreAbstractSimplicialComplex ℕ where
  finite : faces.Finite

/-- The largest faces have `d + 1` vertices. -/
def FiniteComplex.HasDimension (K : FiniteComplex) (d : ℕ) : Prop :=
  (∀ s ∈ K.faces, s.card ≤ d + 1) ∧ ∃ s ∈ K.faces, s.card = d + 1

/-- Mathlib's geometric realization, in which the vertex `v` is the `v`-th unit vector and a face is the convex hull of its
vertices. We view it in `ℕ → ℝ`. It uses only finitely many coordinates, so the topology that it inherits is Euclidean. -/
def FiniteComplex.realization (K : FiniteComplex) : Set (ℕ → ℝ) :=
  (⇑) '' (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space

/-- An integral chain: a formal sum of simplices, each of them oriented by the order of its vertices. -/
abbrev Chain : Type := Finset ℕ →₀ ℤ

/-- The boundary operator `∂[v₀, …, vₙ] = ∑ (-1)ⁱ [v₀, …, vᵢ₋₁, vᵢ₊₁, …, vₙ]`. The boundary of a vertex is the empty
simplex, as in reduced homology. -/
def boundary : Chain →ₗ[ℤ] Chain :=
  Finsupp.linearCombination ℤ fun s => ∑ v ∈ s, Finsupp.single (s.erase v) ((-1) ^ (s.filter (· < v)).card)

/-- The formal sums of the faces of `K` and the empty simplex. -/
def FiniteComplex.chains (K : FiniteComplex) : Submodule ℤ Chain := Finsupp.supported ℤ ℤ (insert ∅ K.faces)

/-- The reduced integral homology of `K` vanishes: every cycle in `K` is the boundary of a chain in `K`. -/
def FiniteComplex.IsAcyclic (K : FiniteComplex) : Prop := ∀ z ∈ K.chains, boundary z = 0 → ∃ c ∈ K.chains, boundary c = z

end TwoRelators
