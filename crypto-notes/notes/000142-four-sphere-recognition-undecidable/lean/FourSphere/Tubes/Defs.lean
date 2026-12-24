import FourSphere.Topology.OpenEmbedding
import FourSphere.Semilinear.Defs
import FourSphere.Homotopy.Defs

/-!
# Framed circles and framed spheres

A framed sphere in `N` is given by a product neighbourhood, that is, by a PL open embedding of the product of the unit
sphere of `R p` and a ball of `R q`. Only its germ along the core matters. In a 4-manifold, circles have `(p, q) = (2, 3)`
and 2-spheres have `(p, q) = (3, 2)`.
-/
namespace FourSphere

open Set Metric

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coords F] [Group G] {p q : ℕ}

/-- A PL homeomorphism, with rational data, from `A` onto an open subset of `N`. -/
structure IsPLEmb (f : E → F) (A : Set E) (N : Set F) : Prop extends IsOpenEmb f A N where
  isSemilinear : IsSemilinearMap f

/-- A PL homeomorphism of the whole space that moves only a compact part of `Ω`. -/
structure IsMove (Ω : Set E) (h : Equiv.Perm E) : Prop where
  isSemilinear : IsSemilinearMap h
  continuous : Continuous h
  continuous_symm : Continuous h.symm
  support : ∃ C, IsCompact C ∧ C ⊆ Ω ∧ ∀ x ∉ C, h x = x

/-- The product of the unit sphere of `R p` and the open ball of radius `r` in `R q`. -/
def tube (r : ℝ) : Set (R p × R q) := {a | ‖a.1‖ = 1 ∧ ‖a.2‖ < r}

/-- The maps `T i` embed disjoint copies of the tube of radius `r` in `N`. -/
structure FramedAt (N : Set E) (T : ι → R p × R q → E) (r : ℝ) : Prop where
  pos : 0 < r
  emb : ∀ i, IsPLEmb (T i) (tube r) N
  disjoint : ∀ i j, ∀ a ∈ tube r, ∀ b ∈ tube r, T i a = T j b → i = j

/-- A family of disjoint framed spheres in `N`. -/
def IsFramed (N : Set E) (T : ι → R p × R q → E) : Prop := ∃ r, FramedAt N T r

/-- The union of the spheres themselves. -/
def core (T : ι → R p × R q → E) : Set E := {z | ∃ i x, ‖x‖ = 1 ∧ T i (x, 0) = z}

/-- Two families of framed spheres agree near their cores. -/
def SameGerm (T T' : ι → R p × R q → E) : Prop := ∃ r > 0, ∀ i, EqOn (T i) (T' i) (tube r)

/-- The core of the framed circle `T` represents the conjugacy class of `g`. -/
def Holonomy.ReadsCore {X : Set E} (m : Holonomy X G) (T : R 2 × R q → E) (g : G) : Prop :=
  m.Reads (fun t => T (circle t, 0)) g

/-- The small circles around the framed sphere `S` represent the conjugacy class of `g`. -/
def Holonomy.ReadsMeridian {X : Set E} (m : Holonomy X G) (S : R p × R 2 → E) (g : G) : Prop :=
  ∃ r > 0, ∀ x, ‖x‖ = 1 → ∀ ε : ℝ, 0 < ε → ε < r → m.Reads (fun t => S (x, ε • circle t)) g

/-- The framed 2-spheres `S i` form a link in `ℝ⁴` whose group is `G`, with the meridians `μ i`. -/
def HasGroup (S : ι → R 3 × R 2 → R 4) (μ : ι → G) : Prop :=
  IsFramed univ S ∧ ∃ m : Marking (core S)ᶜ G, ∀ i, m.ReadsMeridian (S i) (μ i)

/-- Some 2-knot has the group `G`, with the meridian `μ`. -/
def IsKnotGroup (G : Type) [Group G] (μ : G) : Prop := ∃ S, HasGroup S fun _ : Unit => μ

end FourSphere
