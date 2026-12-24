import Mathlib

/-!
# Groups that act on a tiling by ideal polygons

The lifts of the powers of a periodic class form a group `G`, which preserves a tiling of the plane by ideal polygons.
This file describes the situation without geometry, by the action of `G` on the oriented edges. We call the result a
*dessin*, after the dessins d'enfants, which are given by permutations in the same way.

The quotient is an orbifold. Its cone points lie under centres of polygons and midpoints of edges, and its punctures lie
under the cusps. The *mark* of such a point is the element of `G` that turns about it by the least positive angle. In
other words, it is the loop around the point of the orbifold.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {G X ι : Type} [Group G] [MulAction G X]

/-- `c` is the mark of the cycle of `σ` through `x`: under `σ`, the point `x` first returns to its `G`-orbit at
`c • x`. -/
def IsMark (σ : Perm X) (x : X) (c : G) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = c • x ∧ ∀ j, 0 < j → j < k → ∀ g : G, (σ ^ j) x ≠ g • x

variable (G) in
/-- In the quotient by `G`, the two points lie on the same cycle of `σ`. -/
def SameCycleMod (σ : Perm X) (x y : X) : Prop := ∃ (k : ℤ) (g : G), (σ ^ k) x = g • y

variable (G X) in
/-- `X` is the set of oriented edges of a tiling by ideal polygons, and `G` acts on it freely with finitely many
orbits. -/
structure Dessin where
  /-- The next side of the polygon on the left. -/
  next : Perm X
  /-- The same edge in the other direction. -/
  rev : Perm X
  rev_rev : ∀ x, rev (rev x) = x
  next_smul : ∀ (g : G) x, next (g • x) = g • next x
  rev_smul : ∀ (g : G) x, rev (g • x) = g • rev x
  free : IsCancelSMul G X
  nonempty : Nonempty X
  finite : ∃ F : Finset X, ∀ x, ∃ g : G, g • x ∈ F
  /-- Infinitely many edges meet at each vertex. -/
  ideal : ∀ x (k : ℕ), ((next * rev) ^ k) x = x → k = 0
  connected : ∀ x y, Relation.ReflTransGen (fun a b => b = rev a ∨ b = next a) x y
  /-- The polygons form a tree, so a function on them can have any prescribed jumps across the edges. -/
  tree : ∀ (H : Type) [Group H] (jump : X → H), (∀ x, jump (rev x) = (jump x)⁻¹) →
    ∃ F : X → H, ∀ x, F (next x) = F x ∧ F (rev x) = F x * jump x

namespace Dessin

variable (D : Dessin G X)

/-- The turns about the centre of the polygon, about the midpoint of the edge, and about its initial vertex. -/
def σ : Fin 3 → Perm X
  | 0 => D.next
  | 1 => D.rev
  | 2 => (D.next * D.rev)⁻¹

/-- The family `m` has exactly one mark for each cone point and each puncture of the quotient. -/
def Marks (m : ι → G) : Prop := ∃ (s : ι → Fin 3) (x : ι → X), (∀ i, IsMark (D.σ (s i)) (x i) (m i) ∧ m i ≠ 1) ∧
  ∀ t y (c : G), IsMark (D.σ t) y c → c ≠ 1 → ∃! i, s i = t ∧ SameCycleMod G (D.σ t) (x i) y

end Dessin

end MappingClasses
