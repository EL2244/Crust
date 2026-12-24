import Mathlib
import ThreeXors.ThinTables.Tables.BlindTables

/-! # Wire systems (Definition 25.1)

The reduction garbles a layered circuit whose values are tables. Each wire carries either a hidden bit or a sum of
products of at most two wires one level lower, with tables as coefficients, and its value is blind to its window. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- A wire system: wires with levels and windows, and edges `Ed`. Each edge into a wire has two tails (`kid`), which are
wires one level lower or `none` for the constant 1. -/
structure Wires (X V : Type) : Type 1 where
  (Wire Ed : Type)
  [finWire : Fintype Wire] [finEd : Fintype Ed]
  level : Wire → ℕ
  /-- The position of the hidden bit that a wire of level 0 carries. -/
  inp : Wire → V
  /-- The two tails of an edge into a wire. -/
  kid : Wire → Ed → Bool → Option Wire
  /-- The window, to which the value of the wire and the tables on its edges are blind. -/
  win : Wire → Finset X
  kid_level : ∀ g e z g', kid g e z = some g' → level g' + 1 = level g
  kid_win : ∀ g e z g', kid g e z = some g' → win g ⊆ win g'

attribute [instance] Wires.finWire Wires.finEd

namespace Wires
variable {X V : Type} (W : Wires X V)

/-- The wires are evaluated at the hidden bits `c`: they have the values `val` when the edges carry the tables
`coef`. -/
structure Runs (c : V → F2) (coef : W.Wire → W.Ed → Table X) (val : W.Wire → Table X) : Prop where
  coef_mem : ∀ g e, coef g e ∈ Bl (W.win g)
  val_mem : ∀ g, val g ∈ Bl (W.win g)
  val_inp : ∀ g, W.level g = 0 → val g = fun _ => c (W.inp g)
  val_eq : ∀ g, W.level g ≠ 0 → val g = ∑ e, coef g e * ((W.kid g e false).elim 1 val * (W.kid g e true).elim 1 val)

/-- For each wire, a set that contains its descendants. Up to level `L`, these sets have at most `N` elements. -/
structure Below (L N : ℕ) : Type where
  desc : W.Wire → Finset W.Wire
  self : ∀ g, g ∈ desc g
  kid : ∀ g g' e z g'', g' ∈ desc g → W.kid g' e z = some g'' → g'' ∈ desc g
  win : ∀ g g', g' ∈ desc g → W.win g ⊆ W.win g'
  card : ∀ g, W.level g ≤ L → (desc g).card ≤ N

end Wires

end Pke.IndependentFactors
