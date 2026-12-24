import MirrorTheory.Definitions
import Shared.Probability.Basic
/-!
# Points glued into rigid sets

The birthday problem of Section 2.1. Systems of equations, the counterexamples and the two constructions all meet here.
-/
noncomputable section
open Finset

namespace MirrorTheory

/-- Points `V` glued into rigid sets, which are indexed by `ι` and may be empty. The point `a` belongs to the set `part a`, in
which it has the position `offset a`. -/
structure Glued (G V ι : Type) where
  part : V → ι
  offset : V → G

namespace Glued
variable {G V ι : Type} [Group G] (X : Glued G V ι)

/-- Where the points land when each set `j` is translated by `g j`. -/
def throw (g : ι → G) (a : V) : G := g (X.part a) * X.offset a

/-- Different points of one set have different positions. -/
def NonDegenerate : Prop := ∀ a b, X.part a = X.part b → X.offset a = X.offset b → a = b

/-- The points of the set `j`. -/
def points [Fintype V] [DecidableEq ι] (j : ι) : Finset V := {a | X.part a = j}

/-- The probability that no two points collide when the sets are thrown independently and uniformly. -/
def noCollision [Finite G] [Finite ι] : ℝ := (unif (ι → G)).pr fun g => (X.throw g).Injective

end Glued
end MirrorTheory
