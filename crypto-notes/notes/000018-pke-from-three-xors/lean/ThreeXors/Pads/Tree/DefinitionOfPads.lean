import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds

/-! # Mask systems and pads

Definition 18.10. A mask system (`PadTree`) prescribes the windows of the factors at given cuts, and a space of masks.
It has pads (`PadTree.Holds`) if, for every window D and all cuts, a uniform mask plus a sum of such products can be
made to look like a uniform table blind to D. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- A mask system (Definition 18.10), with a length for the keys. `Node` indexes the products, and `lam` is the paper's
Ω, the set inside which a product respects its cut. `Leaf` indexes the summands of the mask, and `leaf` is the paper's
Π, the window of a summand. -/
structure PadTree (X : Type) : Type 1 where
  /-- The indices of the products. -/
  Node : Type
  /-- The indices of the summands of the mask. -/
  Leaf : Type
  [finNode : Fintype Node]
  [decNode : DecidableEq Node]
  [finLeaf : Fintype Leaf]
  /-- The number of bits in a key. -/
  keyLen : ℕ
  /-- The set inside which a product respects its cut. -/
  lam : Node → Finset X
  /-- The window of a summand of the mask. -/
  leaf : Leaf → Finset X

attribute [instance] PadTree.finNode PadTree.decNode PadTree.finLeaf

namespace PadTree
variable {X : Type} [DecidableEq X] (T : PadTree X)

/-- The key of a pad, which determines its factors. -/
abbrev Key : Type := Fin T.keyLen → F2

/-- The windows of the two factors of the product `y`. Both contain `D`. The factor `0` is also blind to the part of
`lam y` outside the cut `S y`, and the factor `1` to the part inside it. -/
def win (D : Finset X) (S : T.Node → Finset X) (y : T.Node) (a : Fin 2) : Finset X :=
  D ∪ if a = 0 then T.lam y \ S y else T.lam y ∩ S y

/-- The space of masks over `D`: the sums of tables that are blind to `D` and to the window of a leaf. -/
def mask (D : Finset X) : Sub X := ⨆ f, Bl (D ∪ T.leaf f)

variable [Fintype X]

/-- The mask system has (s, ε)-pads of width `idx` (Definition 18.10), whose factors are computed from the key by
circuits of size `size`. The entries in a row of the array share their first factors, and those in a column their second
factors. -/
def Holds (idx size s : ℕ) (ε : ℝ) : Prop :=
  ∀ (D : Finset X) (S : T.Node → Finset X) (A B : Type) [Fintype A] [Fintype B],
    Fintype.card A ≤ 2 ^ idx → Fintype.card B ≤ 2 ^ idx →
    ∃ (P : T.Key → T.Node → A → Table X) (Q : T.Key → T.Node → B → Table X),
      (∀ k y a, P k y a ∈ Bl (T.win D S y 0)) ∧ (∀ k y b, Q k y b ∈ Bl (T.win D S y 1)) ∧
      HasCirc P size ∧ HasCirc Q size ∧
      (law fun (p : T.Key × (A × B → T.mask D)) (i : A × B) => (p.2 i : Table X) + ∑ y, P p.1 y i.1 * Q p.1 y i.2)
        ≈[s, ε] law fun (t : A × B → Bl D) (i : A × B) => (t i : Table X)

end PadTree

end Pke.Keys
