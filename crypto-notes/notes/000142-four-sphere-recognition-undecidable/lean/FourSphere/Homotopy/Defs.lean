import FourSphere.Definitions.PiecewiseLinear

/-!
# Reading paths as elements of a group

Our spaces are subsets of some ambient space. A *marking* of a space by a group `G` is an isomorphism of its fundamental
group with `G`, in a form that needs no base point: every path is given an element of `G`. A free loop then reads as a
conjugacy class.
-/
noncomputable section

namespace FourSphere

open Set Metric

variable {E G : Type} [TopologicalSpace E] [Group G] {X Y : Set E} {x y : X}

/-- A path in a subspace is a path in any larger one. -/
def _root_.Path.mono (p : Path x y) (h : X ⊆ Y) : Path (inclusion h x) (inclusion h y) := p.map (continuous_inclusion h)

/-- A path in a subspace, as a curve in the ambient space that stands still before the time 0 and after the time 1. -/
def _root_.Path.curve (p : Path x y) (t : ℝ) : E := p.extend t

/-- A homomorphism from the fundamental groupoid of `X` to the group `G`, given by its values on paths. -/
structure Holonomy (X : Set E) (G : Type) [Group G] where
  hol : ∀ {x y : X}, Path x y → G
  hol_trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), hol (p.trans q) = hol p * hol q
  hol_homotopic : ∀ {x y : X} {p q : Path x y}, p.Homotopic q → hol p = hol q

/-- A holonomy that identifies the homotopy classes of paths between any two points with `G`. It exists exactly when `X`
is path connected and has fundamental group `G`. -/
structure Marking (X : Set E) (G : Type) [Group G] extends Holonomy X G where
  nonempty : X.Nonempty
  injective : ∀ {x y : X} {p q : Path x y}, hol p = hol q → p.Homotopic q
  surjective : ∀ (x y : X) (g : G), ∃ p : Path x y, hol p = g

/-- The curve `γ` is a loop in `X` that represents the conjugacy class of `g`. -/
def Holonomy.Reads (m : Holonomy X G) (γ : ℝ → E) (g : G) : Prop :=
  ∃ (x : X) (p : Path x x), p.curve = γ ∧ IsConj (m.hol p) g

/-- The loops that represent `g` can be shrunk to a point in the larger space `Y`. -/
def Holonomy.DiesIn (m : Holonomy X G) (h : X ⊆ Y) (g : G) : Prop :=
  ∀ (x : X) (p : Path x x), IsConj (m.hol p) g → (p.mono h).Homotopic (.refl _)

/-- The function that is 1 near 0, is -1 far from 0, and falls linearly for `1 ≤ |s| ≤ 3`. -/
def trapezoid (s : ℝ) : ℝ := max (-1) (min 1 (2 - |s|))

/-- Once around the unit circle of `R 2`, which is a square: anticlockwise from the corner `(-1, -1)`, at constant
speed. -/
def circle (t : ℝ) : R 2 := ![trapezoid (8 * t - 3), trapezoid (8 * t - 5)]

end FourSphere
