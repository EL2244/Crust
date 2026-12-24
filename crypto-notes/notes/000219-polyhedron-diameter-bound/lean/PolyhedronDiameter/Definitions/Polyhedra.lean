import Mathlib

/-!
# Polyhedra and their graphs

Everything that Theorem 1.1 speaks of. A polyhedron is a set of points. Its dimension, facets, vertices and edges are
defined from that set alone, and do not depend on the inequalities that describe it. It may be unbounded, it need not be
simple, and it need not fill the space that it lies in.

The *faces* of `Q` are Mathlib's exposed sets: `IsExposed ℝ Q S` says that `S` is empty, or is the set of points at which
some continuous linear function attains its maximum on `Q`. The statements are about ℝ^m, where every linear function is
continuous, so the norm plays no part in them.
-/

noncomputable section
namespace PolyhedronDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A *polyhedron* is the set of solutions of finitely many linear inequalities. -/
def IsPolyhedron (Q : Set E) : Prop :=
  ∃ (k : ℕ) (a : Fin k → E →ₗ[ℝ] ℝ) (β : Fin k → ℝ), Q = {p | ∀ i, a i p ≤ β i}

/-- The *dimension* of a nonempty set is that of its affine hull. -/
def dim (S : Set E) : ℕ := Module.finrank ℝ (vectorSpan ℝ S)

/-- The *facets* are the nonempty faces of dimension one less than that of `Q`. -/
def facets (Q : Set E) : Set (Set E) := {S | IsExposed ℝ Q S ∧ S.Nonempty ∧ dim S + 1 = dim Q}

/-- The *vertices* are the points that are faces. -/
abbrev vertices (Q : Set E) : Set E := Q.exposedPoints ℝ

/-- The *graph* of `Q` consists of its vertices and its bounded edges: two different vertices are adjacent if the
segment between them is a face. -/
def graph (Q : Set E) : SimpleGraph (vertices Q) := .fromRel fun u v => IsExposed ℝ Q (segment ℝ u.1 v.1)

/-- **Δ(d, n)** is the largest diameter of the graph of a pointed `d`-dimensional polyhedron with at most `n` facets, in
any space ℝ^m. It would be infinite if these diameters were unbounded, or if one of the graphs were not connected. It is
zero for `n < d`, when there is no such polyhedron. -/
def Δ (d n : ℕ) : ℕ∞ :=
  ⨆ (m : ℕ) (Q : Set (Fin m → ℝ)) (_ : IsPolyhedron Q ∧ (vertices Q).Nonempty ∧ dim Q = d ∧ (facets Q).encard ≤ n),
    (graph Q).ediam

end PolyhedronDiameter
