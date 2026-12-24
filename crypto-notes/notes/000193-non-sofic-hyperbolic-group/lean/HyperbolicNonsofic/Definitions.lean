import Mathlib

/-!
# Definitions

The general notions that the statements use and Mathlib lacks: hyperbolic groups, sofic groups, CAT(−1) spaces, and the
links, covers and cochains of simplicial complexes. All but the last two definitions are standard.

[BH] is Bridson and Haefliger, *Metric Spaces of Non-Positive Curvature*.
-/

noncomputable section

open Finset

namespace HyperbolicNonsofic

/-! ## Groups -/

/-- A graph is hyperbolic if it is connected and its distances satisfy Gromov's four-point condition for some `δ`
[BH, III.H.1.20]. -/
structure IsHyperbolic {V : Type*} (G : SimpleGraph V) : Prop where
  connected : G.Connected
  four_point : ∃ δ : ℕ, ∀ x y z w,
    G.dist x y + G.dist z w ≤ max (G.dist x z + G.dist y w) (G.dist x w + G.dist y z) + 2 * δ

/-- The group has a finite generating set whose Cayley graph is hyperbolic. -/
def WordHyperbolic (Γ : Type*) [Group Γ] : Prop :=
  ∃ S : Finset Γ, Subgroup.closure (S : Set Γ) = ⊤ ∧ IsHyperbolic (.mulCayley (S : Set Γ))

/-- On any finite subset `F`, the group can be imitated by permutations of a finite nonempty set: products are right at
all but an `ε` fraction of the points, and nontrivial elements fix at most an `ε` fraction of them. -/
def Sofic (Γ : Type*) [Group Γ] : Prop :=
  ∀ (F : Finset Γ) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (σ : Γ → Equiv.Perm (Fin n)), 0 < n ∧
    (∀ g ∈ F, ∀ h ∈ F, hammingDist ⇑(σ g * σ h) ⇑(σ (g * h)) ≤ ε * n) ∧
    (∀ g ∈ F, g ≠ 1 → #{w | σ g w = w} ≤ ε * n)

/-- Only `1` has finite order. (Mathlib's `IsMulTorsionFree` asks for unique roots, which is more.) -/
def TorsionFree (Γ : Type*) [Group Γ] : Prop := ∀ g : Γ, IsOfFinOrder g → g = 1

/-! ## CAT(−1) spaces

The hyperbolic plane is Mathlib's `UpperHalfPlane`, whose metric is Poincaré's, of curvature −1. -/

/-- The point `p` is between `x` and `y`. In a geodesic space this says that it lies on a geodesic from `x` to `y`. -/
def Between {M : Type*} [Dist M] (x p y : M) : Prop := dist x p + dist p y = dist x y

/-- A triangle `xyz` with a point `p` on the side `xy` and a point `q` on the side `xz`. -/
structure MarkedTriangle (M : Type*) [Dist M] where
  (x y z p q : M)
  p_between : Between x p y
  q_between : Between x q z

/-- `Δ'` is a comparison triangle for `Δ`: it has the same side lengths and is marked at the same places. -/
structure MarkedTriangle.IsComparison {M : Type*} [Dist M] (Δ : MarkedTriangle M)
    (Δ' : MarkedTriangle UpperHalfPlane) : Prop where
  xy : dist Δ'.x Δ'.y = dist Δ.x Δ.y
  xz : dist Δ'.x Δ'.z = dist Δ.x Δ.z
  yz : dist Δ'.y Δ'.z = dist Δ.y Δ.z
  xp : dist Δ'.x Δ'.p = dist Δ.x Δ.p
  xq : dist Δ'.x Δ'.q = dist Δ.x Δ.q

/-- A metric space is CAT(−1) if any two points are joined by a geodesic, and no triangle is fatter than its comparison
triangle in the hyperbolic plane [BH, II.1.1]. -/
structure CATMinusOne (M : Type*) [MetricSpace M] : Prop where
  geodesic : ∀ x y : M, ∃ c : ℝ → M, c 0 = x ∧ c (dist x y) = y ∧ Isometry ((Set.Icc 0 (dist x y)).domRestrict c)
  thin : ∀ (Δ : MarkedTriangle M) Δ', Δ.IsComparison Δ' → dist Δ.p Δ.q ≤ dist Δ'.p Δ'.q

/-- Some ball around each point is CAT(−1) in the induced metric [BH, II.1.2]. -/
def LocallyCATMinusOne (M : Type*) [MetricSpace M] : Prop := ∀ x : M, ∃ r > 0, CATMinusOne (Metric.ball x r)

end HyperbolicNonsofic

/-! ## Simplicial complexes

In Mathlib's `AbstractSimplicialComplex V`, a face is a nonempty finite set of vertices. -/

namespace AbstractSimplicialComplex

variable {V W : Type} [DecidableEq V] [DecidableEq W] (X : AbstractSimplicialComplex V)

/-- The largest faces have `d + 1` vertices. -/
def HasDimension (d : ℕ) : Prop := IsGreatest (card '' X.faces) (d + 1)

def triangles : Set (Finset V) := {s ∈ X.faces | #s = 3}

/-- The space of the complex: the union of the convex hulls of its faces, with the vertices placed at the unit vectors.
Its topology is the usual one if each vertex lies in finitely many faces. -/
def realization : Set (V → ℝ) := ⋃ s ∈ X.faces, convexHull ℝ ((Pi.single · 1) '' (s : Set V))

/-- The topology of the complex comes from a locally CAT(−1) metric. -/
def HasLocallyCATMinusOneMetric : Prop :=
  ∃ (M : Type) (_ : MetricSpace M), Nonempty (X.realization ≃ₜ M) ∧ HyperbolicNonsofic.LocallyCATMinusOne M

/-- The graph of vertices and edges. The complex is connected if this graph is. -/
def skeleton : SimpleGraph V := .fromRel fun u v => {u, v} ∈ X.faces

/-- The link of `v` in a complex of dimension two has an edge `ab` for each triangle `vab`. (The vertices that are not
neighbours of `v` are kept as isolated points.) -/
def link (v : V) : SimpleGraph V := .fromRel fun a b => {v, a, b} ∈ X.triangles

/-- The map `p` on vertices makes `Y` a cover of `X`: it collapses no face, and it matches the faces at each vertex `w`
with the faces at `p w`. -/
structure IsCover (Y : AbstractSimplicialComplex W) (X : AbstractSimplicialComplex V) (p : W → V) : Prop where
  injOn : ∀ s ∈ Y.faces, Set.InjOn p s
  bijOn : ∀ w, Set.BijOn (image p) {s ∈ Y.faces | w ∈ s} {s ∈ X.faces | p w ∈ s}

/-- The coboundary modulo 2. On a triangle, it is the sum of `β` over the three edges. (A cochain is a function on
all finite sets of vertices, of which only the values on edges or on triangles are used.) -/
def coboundary (β : Finset W → ZMod 2) (s : Finset W) : ZMod 2 := ∑ v ∈ s, β (s.erase v)

/-- The triangles of `Y` on which the coboundary of `β` differs from the pullback of `φ` along `p`. If `φ` says which
lamps are lit and `β` which switches are pressed, these are the lamps that end up on. -/
def mismatches (Y : AbstractSimplicialComplex W) (p : W → V) (φ : Finset V → ZMod 2) (β : Finset W → ZMod 2) :
    Set (Finset W) :=
  {t ∈ Y.triangles | coboundary β t ≠ φ (t.image p)}

/-- On every finite nonempty cover of `X`, every coboundary differs from the pullback of `φ` on more than the fraction
`c` of the triangles. -/
def FarFromCoboundariesOnCovers (φ : Finset V → ZMod 2) (c : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (Y : AbstractSimplicialComplex W) (p : W → V),
    Y.IsCover X p → ∀ β, c * Y.triangles.ncard < (Y.mismatches p φ β).ncard

end AbstractSimplicialComplex
