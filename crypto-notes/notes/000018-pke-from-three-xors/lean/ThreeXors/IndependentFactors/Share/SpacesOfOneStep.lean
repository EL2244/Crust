import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.IndependentFactors.Share.SumsOverClasses

/-! # The windows of one step

Construction 20.17. Each left component has two branches, and each branch has two row schemes, with the signs + and −
(`Arrays`). The shares are the products of rows of one scheme with common factors of the other. The products that
involve the mask of a row are left over (`Arrays.next`).

This file has the windows and spaces. The tables are in `SecretMatrixCancellation` and `IdentityOfOneStep`. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X : Type} [DecidableEq X]

/-- The row schemes `G g e` of one step. A branch `g` is a left component and a bit, and the sign `e` is `true` for +.
The uniform common factors will be replaced by pads of the mask system `T`, with the cuts `S`. -/
structure Arrays (P : Pairs X) (Name Col Mask : Type) : Type 1 where
  G : P.A × F2 → Bool → Rows X Name Col Mask
  T : PadTree X
  S : P.A × F2 → Bool → Col → T.Node → Finset X

namespace Arrays
variable {P : Pairs X} {Name Col Mask : Type} (a : Arrays P Name Col Mask)

/-- The nesting conditions of Section 20.3. The first two are (Left-nested), the next two are (Cross-nested), and the
last is (Right-nested). -/
structure Good : Prop where
  base_left : ∀ g, (a.G g true).base ⊆ P.α g.1
  left_common : ∀ g y, P.α g.1 ⊆ (a.G g true).common y
  base_own : ∀ g e y, (a.G g e).base ⊆ (a.G g (!e)).own y
  own_common : ∀ g e y y', (a.G g (!e)).own y ⊆ (a.G g e).common y'
  own_right : ∀ g y j, P.orgB j = P.orgA g.1 → (a.G g true).own y ⊆ P.β j

/-- The shares that belong to keyed common factors, by branch, sign and factor. -/
abbrev Keyed (_ : Arrays P Name Col Mask) : Type := (P.A × F2) × Bool × Name

/-- The shares that belong to uniform common factors. Such a factor is replaced by a pad, and each product of the pad
gives a share. -/
abbrev Opened : Type := (P.A × F2) × Bool × Col × a.T.Node

/-- The windows of the two factors of a product in the pad of a uniform common factor. -/
def opened (x : a.Opened) : Fin 2 → Finset X :=
  a.T.win ((a.G x.1 x.2.1).common (.inr x.2.2.1)) (a.S x.1 x.2.1 x.2.2.1) x.2.2.2

variable [Fintype Name] [Fintype Col] [Fintype Mask]

/-- The products that a step leaves over. For each old origin, the masks in its posts are multiplied by its right
factor. For each share there is a product like the share itself, with the masks of the row in place of the row. -/
noncomputable def next : Pairs X where
  O := P.O ⊕ a.Keyed ⊕ a.Opened
  A := ((P.A × F2) ⊕ a.Keyed ⊕ a.Opened) × Mask
  B := P.B ⊕ a.Keyed ⊕ a.Opened
  orgA i := i.1.map (fun g => P.orgA g.1) id
  orgB j := j.map P.orgB id
  α
    | (.inl g, m) => (a.G g true).mask m ∪ P.α g.1
    | (.inr (.inl x), m) => (a.G x.1 (!x.2.1)).mask m ∪ (a.G x.1 x.2.1).own (.inl x.2.2)
    | (.inr (.inr x), m) => ((a.G x.1 (!x.2.1)).mask m ∪ (a.G x.1 x.2.1).own (.inr x.2.2.1)) ∩ a.opened x 0
  β
    | .inl j => P.β j
    | .inr (.inl x) => (a.G x.1 x.2.1).common (.inl x.2.2)
    | .inr (.inr x) => a.opened x 1

/-- The origin from which a product is left over. -/
def parent : a.next.O → P.O := Sum.elim id (Sum.elim (fun x => P.orgA x.1.1) fun x => P.orgA x.1.1)

end Arrays

variable {P : Pairs X} {Name Col Mask Cl : Type} [Fintype Name] [Fintype Col] [Fintype Mask] [Fintype Cl]
  {a : Arrays P Name Col Mask}

/-- The composite of one step and a sharing of what it leaves over. It has one new aggregate for each class of origins.
In the branch with the bit t, the shares with the sign + lie on the side t and the others on the side t + 1. -/
noncomputable def Share.step (σ : Share a.next) (cls : P.O → Cl) : Share P where
  L := Cl ⊕ σ.L
  J := (a.Keyed ⊕ a.Opened) ⊕ σ.J
  space := Sum.elim (P.classSpace cls) σ.space
  org := Sum.elim (fun x => a.parent (.inr x)) fun j => a.parent (σ.org j)
  side := Sum.elim (Sum.elim (fun x => x.1.2 + if x.2.1 then 0 else 1) fun x => x.1.2 + if x.2.1 then 0 else 1) σ.side
  win
    | .inl (.inl x) => ![(a.G x.1 x.2.1).own (.inl x.2.2), (a.G x.1 x.2.1).common (.inl x.2.2)]
    | .inl (.inr x) => ![(a.G x.1 x.2.1).own (.inr x.2.2.1) ∩ a.opened x 0, a.opened x 1]
    | .inr j => σ.win j
  rest o := P.cross cls o ⊔
    (⨆ (g : P.A × F2) (_ : P.orgA g.1 = o) (e) (w) (f),
      Bl ((a.G g e).own (.inr w) ∩ ((a.G g e).common (.inr w) ∪ a.T.leaf f))) ⊔
    ⨆ (o') (_ : a.parent o' = o), σ.rest o'
  cof o := Sum.elim (fun c => if c = cls o then P.rightSpace o else ⊥)
    fun l => ⨆ (o') (_ : a.parent o' = o), σ.cof o' l

end Pke.IndependentFactors
