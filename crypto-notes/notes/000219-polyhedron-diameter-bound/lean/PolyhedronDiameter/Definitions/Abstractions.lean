import PolyhedronDiameter.Definitions.LayerSystems

/-!
# Abstractions of polyhedra

The definitions of Section 9.3.
-/

namespace PolyhedronDiameter
open Finset

variable {V : Type*} [DecidableEq V]

/-- A *connected layer family* of dimension `d`, as defined by Eisenbrand, Hähnle, Razborov and Rothvoß. -/
structure IsConnectedLayerFamily (d : ℕ) (ℒ : List (Family V)) : Prop where
  disjoint : ℒ.Pairwise Disjoint
  nonempty : ∀ L ∈ ℒ, L.Nonempty
  card_eq : ∀ L ∈ ℒ, ∀ A ∈ L, #A = d
  between : ∀ L L' L'', [L, L', L''].Sublist ℒ → ∀ A ∈ L, ∀ C ∈ L'', ∃ B ∈ L', A ∩ C ⊆ B

/-- A graph whose vertices are sets is *locally connected* if any two vertices `u` and `v` are joined by a walk all of
whose vertices contain `u ∩ v`. -/
def LocallyConnected {X : Set (Finset V)} (G : SimpleGraph X) : Prop :=
  ∀ u v : X, ∃ p : G.Walk u v, ∀ w ∈ p.support, u.1 ∩ v.1 ⊆ w.1

/-- A complex is *pure* of rank `d`, or dimension `d - 1`, if all its maximal faces have `d` elements. -/
def IsPure (K : Family V) (d : ℕ) : Prop := ∀ T, Maximal (· ∈ K) T → #T = d

/-- In the *dual graph* of a pure complex, two maximal faces are adjacent if they share all but one of their elements. -/
def dualGraph (K : Family V) : SimpleGraph {T | Maximal (· ∈ K) T} := .fromRel fun S T => #(S.1 \ T.1) = 1

/-- A pure complex is *normal* if its dual graph is locally connected. -/
def IsNormal (K : Family V) : Prop := LocallyConnected (dualGraph K)

end PolyhedronDiameter
