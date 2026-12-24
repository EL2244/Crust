import FourSphere.Definitions.Complexes

/-!
# Smooth structures that are compatible with a triangulation

Smooth manifolds are Mathlib's. Compatibility is in the sense of Whitehead, in the form of Lurie, *Topics in Geometric
Topology*, Lecture 3, Definition 1.
-/
noncomputable section

namespace FourSphere

open scoped Manifold ContDiff

/-- The `k`-simplex in `ℝᵏ` whose vertices are the origin and the unit vectors. Unlike `stdSimplex`, it has an interior,
so derivatives within it are unique. -/
def cornerSimplex (k : ℕ) : Set (R k) := {t | 0 ≤ t ∧ ∑ i, t i ≤ 1}

/-- The affine map that takes the vertices of that simplex to the vertices `v 0, …, v k` of a complex. -/
def simplexMap {k : ℕ} (v : Fin (k + 1) → ℕ) (t : R k) : ℕ → ℝ :=
  Pi.single (v 0) (1 - ∑ i, t i) + ∑ i, Pi.single (v i.succ) (t i)

variable (n : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The map `f` is a smooth triangulation of `N`: it is a homeomorphism from `|K|` onto `N`, and on each closed simplex it is
smooth and has an injective derivative. -/
def IsSmoothTriangulation (K : SimplicialComplex) (f : (ℕ → ℝ) → N) : Prop :=
  IsHomeomorph (fun x : K.space => f x) ∧ ∀ k (v : Fin (k + 1) ↪ ℕ), Finset.univ.map v ∈ K.faces →
    ContMDiffOn 𝓘(ℝ, R k) (𝓡 n) ∞ (f ∘ simplexMap v) (cornerSimplex k) ∧
    ∀ t ∈ cornerSimplex k, Function.Injective (mfderivWithin 𝓘(ℝ, R k) (𝓡 n) (f ∘ simplexMap v) (cornerSimplex k) t)

/-- The smooth `n`-manifold `N` is a **smoothing** of the PL manifold `X`: some PL triangulation of `X` is a smooth
triangulation of `N`. In other words, `X` has a compatible smooth structure in which it is diffeomorphic to `N`. -/
def IsSmoothing (X : Set (ℕ → ℝ)) : Prop := ∃ K f, PLHomeomorphic X K.space ∧ IsSmoothTriangulation n N K f

/-- **The round 4-sphere,** with Mathlib's smooth structure. -/
abbrev RoundSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1

end FourSphere
