import Mathlib

/-!
# Piecewise linear maps and manifolds

On compact polyhedra these definitions agree with the usual ones, as in Rourke and Sanderson, *Introduction to
Piecewise-Linear Topology*. Every set to which we apply them lies in a finite-dimensional subspace, where piecewise
linear maps are continuous.
-/
namespace FourSphere

open Set Metric

/-- The space `ℝⁿ`. Its norm is the maximum norm, so that its balls are cubes. -/
abbrev R (n : ℕ) : Type := Fin n → ℝ

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A convex polyhedron is an intersection of finitely many closed half-spaces. -/
def IsConvexPolyhedron (P : Set E) : Prop := ∃ H : Finset (E →ᵃ[ℝ] ℝ), P = {x | ∀ h ∈ H, h x ≤ 0}

/-- The map `f` is piecewise linear on `X`: finitely many convex polyhedra cover `X`, and in each of them `f` is affine. -/
def IsPLOn (f : E → F) (X : Set E) : Prop :=
  ∃ pieces : Finset (Set E), (∀ x ∈ X, ∃ P ∈ pieces, x ∈ P) ∧
    ∀ P ∈ pieces, IsConvexPolyhedron P ∧ ∃ A : E →ᵃ[ℝ] F, EqOn f A (X ∩ P)

/-- The map `f` is a PL homeomorphism from `X` onto `Y`: it is piecewise linear and has a piecewise linear inverse. -/
def IsPLHomeomorphism (f : E → F) (X : Set E) (Y : Set F) : Prop :=
  ∃ g : F → E, IsPLOn f X ∧ IsPLOn g Y ∧ MapsTo f X Y ∧ MapsTo g Y X ∧ InvOn g f X Y

/-- The spaces `X` and `Y` are PL homeomorphic. -/
def PLHomeomorphic (X : Set E) (Y : Set F) : Prop := ∃ f, IsPLHomeomorphism f X Y

variable [TopologicalSpace E]

/-- The set `U` is an open subset of the subspace `X`. -/
def IsOpenIn (U X : Set E) : Prop := ∃ V, IsOpen V ∧ U = V ∩ X

/-- A chart of `X` is a PL homeomorphism from the open cube `(-1, 1)ⁿ` onto an open subset of `X`. -/
def IsChart {n : ℕ} (χ : R n → E) (X : Set E) : Prop := ∃ U, IsOpenIn U X ∧ IsPLHomeomorphism χ (ball 0 1) U

/-- The space `X` is a PL manifold of dimension `n`, without boundary: every point is the centre of a chart. -/
def IsPLManifold (n : ℕ) (X : Set E) : Prop := ∀ x ∈ X, ∃ χ : R n → E, IsChart χ X ∧ χ 0 = x

end FourSphere
