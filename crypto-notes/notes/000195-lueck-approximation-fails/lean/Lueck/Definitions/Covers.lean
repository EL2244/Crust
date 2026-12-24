import Mathlib

/-!
# Covers and their Betti numbers

These notions occur only in Corollary 6.1. Singular homology, covering maps and the fundamental group are Mathlib's.
Dimensions and cardinalities that are infinite count as 0, but those of a finite cover of a finite complex are finite.
-/

noncomputable section

open AlgebraicTopology

namespace Lueck

variable (k : Type) [Field k] (i : ℕ)

/-- The `i`th Betti number of a space over `k`: the dimension of its singular homology. -/
def betti (X : TopCat.{0}) : ℕ := Module.finrank k (((singularHomologyFunctor (ModuleCat k) i).obj (.of k k)).obj X)

variable {X : Type} [TopologicalSpace X] {x : X}

/-- A cover that belongs to the subgroup `N`: a connected covering space whose fundamental group has the image `N`. -/
structure Cover (N : Subgroup (FundamentalGroup X x)) where
  space : TopCat.{0}
  connected : PathConnectedSpace space
  projection : C(space, X)
  isCoveringMap : IsCoveringMap projection
  base : space
  projection_base : projection base = x
  range_eq : (FundamentalGroup.mapOfEq projection projection_base).range = N

variable {N : Subgroup (FundamentalGroup X x)} (E : Cover N)

/-- The number of sheets of a cover. -/
def Cover.sheets : ℕ := Nat.card (E.projection ⁻¹' {x})

/-- The Betti number of a cover, divided by its number of sheets. -/
def Cover.normalizedBetti : ℝ := (betti k i E.space : ℝ) / E.sheets

end Lueck
