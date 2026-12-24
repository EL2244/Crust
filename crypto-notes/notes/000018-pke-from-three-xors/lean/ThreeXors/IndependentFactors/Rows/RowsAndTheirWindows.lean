import ThreeXors.IndependentFactors.ShallowCircuit.ProgramsCarryingTables
import ThreeXors.Pads.Tree.DefinitionOfPads
import Foundations.Notions.Encryption
import Foundations.Notions.Kdm
import Foundations.Program.Closure

/-! # Row schemes

Definitions 20.9 and 20.10. A row is a sum of masks and of products R · G, where the *own* factor R is uniform and
belongs to that row, and the *common* factor G is the same in all rows. A row scheme (`Rows`) lists their windows, and
`Rows.Holds` says that the rows look jointly uniform. The sharing of Section 20 is built from rows.

The scheme `rows` has the shape of a garbled circuit: one product for each wire, and one more for each product in the
pad of that wire. This folder proves it secure, ending in `RowsArePseudorandom`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- A row scheme (Definition 20.9). The common factors indexed by `Col` are uniform. Those indexed by `Name` come from a
key, and the proof of security chooses their distribution. -/
structure Rows (X Name Col Mask : Type) : Type where
  /-- The set on which no row depends. -/
  base : Finset X
  /-- The window of each common factor. -/
  common : Name ⊕ Col → Finset X
  /-- The window of each factor that belongs to a single row. -/
  own : Name ⊕ Col → Finset X
  /-- The window of each mask. -/
  mask : Mask → Finset X

variable {X Name Col Mask : Type} [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask]

/-- The scheme is secure (Definition 20.9): for some distribution `A` of the keyed common factors, up to `2 ^ idx` rows
look jointly uniform. Row `i` is in addition blind to a set `E i`, which lies in the window of every common factor. -/
def Rows.Holds (G : Rows X Name Col Mask) (idx s : ℕ) (ε : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2 ^ idx → ∀ E : I → Finset X, (∀ i y, E i ⊆ G.common y) →
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (A : Ω → Name → Table X), (∀ ω y, A ω y ∈ Bl (G.common (.inl y))) ∧
      (law fun (p : (Ω × ∀ w, Bl (G.common (.inr w))) × (∀ i m, Bl (G.mask m ∪ E i)) × ∀ i y, Bl (G.own y ∪ E i)) i =>
        ∑ m, (p.2.1 i m : Table X) + ∑ y, (p.2.2 i y : Table X) * y.elim (A p.1.1) fun w => (p.1.2 w : Table X))
        ≈[s, ε] law fun (t : ∀ i, Bl (G.base ∪ E i)) i => (t i : Table X)

/-- An item is a product in the pad of an input wire. The circuit has to decrypt its left factor. -/
abbrev Item (T : PadTree X) (V : Type) : Type := (V × V) × T.Node

/-- The indices of the keyed common factors: the products in the pads of the input wires and of the gates. -/
abbrev RowName (T : PadTree X) (V Jx : Type) : Type := Item T V ⊕ (Item T V × Jx) × T.Node

/-- The indices of the uniform common factors, also called columns: the input wires and the gates. -/
abbrev RowCol (T : PadTree X) (V Jx : Type) : Type := V × V ⊕ Item T V × Jx

/-- The indices of the masks: a mask of the pads, alone or multiplied by a table blind to the window of an item. -/
abbrev RowMask (T : PadTree X) (V : Type) : Type := T.Leaf × Option (Item T V)

/-- The row scheme of the mask system `T` (Definition 20.10), with base `D`. `V` indexes the hidden bits, `Jx` the gates
of an item, and `S y` is the cut of the product `y`. The own factors at the columns are blind to `Sg`, the paper's Σ,
while all other tables may depend on it. -/
def rows (T : PadTree X) (V Jx : Type) (D Sg : Finset X) (S : RowName T V Jx → Finset X) :
    Rows X (RowName T V Jx) (RowCol T V Jx) (RowMask T V) where
  base := D
  common
    | .inl (.inl i) => D ∪ (T.lam i.2 \ S (.inl i)) \ Sg
    | .inl (.inr g) => D ∪ ((T.lam g.1.1.2 \ S (.inl g.1.1)) ∩ (T.lam g.2 \ S (.inr g))) \ Sg
    | .inr (.inl _) => Sgᶜ
    | .inr (.inr g) => D ∪ (T.lam g.1.2 \ S (.inl g.1)) \ Sg
  own
    | .inl (.inl i) => D ∪ (T.lam i.2 ∩ S (.inl i)) \ Sg
    | .inl (.inr g) => D ∪ (T.lam g.2 ∩ S (.inr g)) \ Sg
    | .inr _ => D ∪ Sg
  mask m := D ∪ (T.leaf m.1 ∩ m.2.elim Finset.univ fun i => T.lam i.2 \ S (.inl i)) \ Sg

/-- Whatever the windows of the items `Car`, their tables can be selected by hidden bits (`Carries`) with at most `g`
gates in all, each of which belongs to an item. -/
def CarriesAll {R V P : Type} [Bits R] [Fintype V] [Bits P] [Finite P] [Nonempty P] (φ : R × (V → F2) → V → P)
    (X Car : Type) [Fintype X] [Fintype Car] (pair : Car → V × V) (g size s : ℕ) (ε : ℝ) : Prop :=
  ∀ win : Car → Finset X, ∃ w : Wiring Car, (∀ γ, w.item γ ≠ none) ∧ Fintype.card w.Gate ≤ g ∧
    Carries φ win pair w size s ε

end Pke.IndependentFactors
