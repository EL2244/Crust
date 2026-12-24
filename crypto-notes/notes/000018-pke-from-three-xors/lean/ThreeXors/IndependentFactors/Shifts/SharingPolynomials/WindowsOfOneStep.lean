import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.SplitMasksAndSharings
import ThreeXors.Pads.Tree.ShapeOfTree

/-! # The windows of one step, and of the sharing

Constructions 23.29 and 23.33, for abstract row schemes and submasks. `Draw.base` is the split mask of height 0, a
single uniform table. `Draw.step` raises the height: from two row schemes (`Twin`) it takes the row ∗, and replaces the
masks of all rows by split masks. `Top.share` builds the symbolic sharing from rows and split masks. `MasksAlongLevels`
supplies the actual schemes. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- The five purposes of a symbol (Definition 23.24): a mask, an own factor of the row ∗, an own factor that the two
schemes share, or a mask ζ in the pad of a column of the scheme `e`. -/
inductive DrawRole : Type
  /-- A uniform mask, the paper's msk. -/
  | mask
  /-- An own factor of the row ∗ or of the row of a left component, the paper's row. -/
  | left
  /-- An own factor that the two schemes share, the paper's shd. -/
  | shared
  /-- A mask ζ in the pad of a column of the scheme `e`, the paper's + or −. -/
  | col (e : Bool)
  deriving DecidableEq, Fintype

variable {X Cl : Type} [Fintype X] [DecidableEq X]

/-- The split mask of height 0: one symbol with the window `w`. It has no shares, so its whole product with a cofactor,
which has the window `be`, is the remainder. -/
def Draw.base (w be : Finset X) (c : Cl) : Draw X Cl Unit Empty Unit where
  sym := ⟨fun _ => w, fun _ => c⟩
  cls := {c}
  cof := be
  side := nofun
  maskF _ := w
  maskG _ := .univ
  fstF := nofun
  fstG := nofun
  snd := nofun
  rest F G := F = w ∩ be ∧ G = be

namespace Rows
variable {Name Col Mask : Type} (G : Rows X Name Col Mask) (T : PadTree X) (S : Col → T.Node → Finset X)

/-- When the pads of the columns are expanded, Σ F_y G_y becomes a sum of products (F_y P_ξ) Q_ξ and a remainder, by
equation (20.4). This is the index y of the product ξ. -/
def row {Node : Type} : Name ⊕ Col × Node → Name ⊕ Col := Sum.map id Prod.fst

/-- The window of the table P_ξ in the first factor of a product, where `S` gives the cuts of the pads. Outside the
columns P_ξ is 1. -/
def firstWin : Name ⊕ Col × T.Node → Finset X :=
  Sum.elim (fun _ => .univ) fun x => T.win (G.common (.inr x.1)) (S x.1) x.2 0

/-- The part of the window of P_ξ that does not depend on the cuts: the common window of its column. It is used where
P_ξ is a coefficient. -/
def firstBaseWin : Name ⊕ Col × T.Node → Finset X := Sum.elim (fun _ => .univ) fun x => G.common (.inr x.1)

/-- The window of the second factor Q_ξ of a product. -/
def second : Name ⊕ Col × T.Node → Finset X :=
  Sum.elim (fun y => G.common (.inl y)) fun x => T.win (G.common (.inr x.1)) (S x.1) x.2 1

end Rows

/-- The submasks of a step, one for each row and each of its masks. A row is ∗ (`none`), or the row `some (e, y)` that
is multiplied by the common factor `y` of the scheme `e`. -/
abbrev DrawChild (Name Col Mask : Type) : Type := Option (Bool × (Name ⊕ Col)) × Mask

/-- The new symbols of a step: the own factors R_y and R_{y,y'}, and the masks ζ in the pads of the columns of both
schemes. -/
abbrev DrawOwn (Name Col Leaf : Type) : Type := Option (Name ⊕ Col) × (Name ⊕ Col) ⊕ Bool × Col × Leaf

/-- The new shares of a step: a scheme, which determines the side, and one of its products. -/
abbrev DrawProd (Name Col Node : Type) : Type := Bool × (Name ⊕ Col × Node)

/-- The pieces of a row: its summand with the cofactor, its summand with each common factor, and the pieces of its
submasks. The indices `.inr (none, _)` make room for the pieces of the shares of submasks, so that all shares have the
same set of pieces. -/
abbrev RowPiece (Name Col Mask Cp : Type) : Type := Option (Name ⊕ Col) ⊕ Option Mask × Cp

/-- The data of one step of Construction 23.29: two row schemes, `true` for + and `false` for −, cuts `S` for the pads
of their columns, the window `E` of the row ∗, and the window of the cofactor. -/
structure Twin (T : PadTree X) (Name Col Mask : Type) : Type where
  G : Bool → Rows X Name Col Mask
  S : Bool → Col → T.Node → Finset X
  E : Finset X
  cof : Finset X

namespace Twin
variable {T : PadTree X} {Name Col Mask : Type} (a : Twin T Name Col Mask)

/-- The inclusions that a step needs, as in Lemma 23.30(a). The window of each row lies between the base and the common
windows of its scheme, and the cofactor is blind to the own windows of the scheme +. -/
structure Good : Prop where
  base_left : (a.G true).base ⊆ a.E
  left_common : ∀ y, a.E ⊆ (a.G true).common y
  base_own : ∀ e y, (a.G e).base ⊆ (a.G (!e)).own y
  own_common : ∀ e y y', (a.G (!e)).own y ⊆ (a.G e).common y'
  own_cof : ∀ y, (a.G true).own y ⊆ a.cof

/-- The window of a row. -/
def rowWin : Option (Bool × (Name ⊕ Col)) → Finset X
  | none => a.E
  | some (e, y) => (a.G e).own y

/-- The cofactor window of a row, that of the table by which the row is multiplied. -/
def rowCof : Option (Bool × (Name ⊕ Col)) → Finset X
  | none => a.cof
  | some (e, y) => (a.G e).common y

/-- The scheme to which a row belongs. A row that is multiplied by a common factor of one scheme belongs to the
other. -/
def rowLaw : Option (Bool × (Name ⊕ Col)) → Bool
  | none => true
  | some (e, _) => !e

/-- The window of the uniform mask that a submask replaces. -/
def childWin (c : DrawChild Name Col Mask) : Finset X := (a.G (rowLaw c.1)).mask c.2 ∪ a.rowWin c.1

/-- The windows and classes of the new symbols, as in the table of Construction 23.29. -/
def own (κ : DrawRole → Cl) : Symbols X (DrawOwn Name Col T.Leaf) Cl where
  win
    | .inl (i, y) => (a.G true).own y ∪ a.rowWin (i.map (false, ·))
    | .inr (e, w, f) => (a.G e).common (.inr w) ∪ T.leaf f
  cl
    | .inl (none, _) => κ .left
    | .inl (some _, _) => κ .shared
    | .inr (e, _) => κ (.col e)

variable {Sy J Cp : Type} (D : DrawChild Name Col Mask → Draw X Cl Sy J Cp)

/-- The window F_r(ψ) of all factors in a piece of a row. -/
def pieceWin (r : Option (Bool × (Name ⊕ Col))) : RowPiece Name Col Mask Cp → Finset X
  | .inr (some m, c) => (D (r, m)).maskF c
  | _ => a.rowWin r

/-- The further window G_r(ψ) of the coefficients in a piece of a row. -/
def pieceCoefWin (r : Option (Bool × (Name ⊕ Col))) : RowPiece Name Col Mask Cp → Finset X
  | .inl (some z) => (a.G (rowLaw r)).common z
  | .inl none => a.cof
  | .inr (some m, c) => (D (r, m)).maskG c
  | .inr (none, _) => .univ

/-- The submasks `D` suit their rows: their classes lie in `A`, they accept the cofactor of the row, and their spaces
contain those of the uniform masks that they replace. -/
structure Fit (A : Set Cl) : Prop where
  cls : ∀ c, (D c).cls ⊆ A
  cof : ∀ c, (D c).cof ⊆ a.rowCof c.1
  win : ∀ c, ∃ i, (D c).maskF i ⊆ a.childWin c

end Twin

/-- One step of Construction 23.29: the split mask that is the row ∗, when the masks of all rows are replaced by the
submasks `D`. The new symbols have the classes `κ`. A submask in a row of the scheme − has its sides exchanged. -/
def Draw.step {T : PadTree X} {Name Col Mask Sy J Cp : Type} [Inhabited Cp] (a : Twin T Name Col Mask)
    (κ : DrawRole → Cl) (A : Set Cl) (D : DrawChild Name Col Mask → Draw X Cl Sy J Cp) :
    Draw X Cl (DrawOwn Name Col T.Leaf ⊕ DrawChild Name Col Mask × Sy)
      (DrawProd Name Col T.Node ⊕ DrawChild Name Col Mask × J) (RowPiece Name Col Mask Cp) where
  sym := ⟨Sum.elim (a.own κ).win fun x => (D x.1).sym.win x.2, Sum.elim (a.own κ).cl fun x => (D x.1).sym.cl x.2⟩
  cls := A ∪ .range κ
  cof := a.cof
  side := Sum.elim (fun x => if x.1 then 0 else 1) fun x => (D x.1).side x.2 + if Twin.rowLaw x.1.1 then 0 else 1
  maskF := a.pieceWin D none
  maskG := a.pieceCoefWin D none
  fstF
    | .inl (e, x), c => a.pieceWin D (some (e, Rows.row x)) c ∩ (a.G e).firstWin T (a.S e) x
    | .inr x, c => (D x.1).fstF x.2 (c.elim (fun _ => default) Prod.snd)
  fstG
    | .inl (e, x), c => a.pieceCoefWin D (some (e, Rows.row x)) c ∩ (a.G e).firstBaseWin T x
    | .inr x, c => (D x.1).fstG x.2 (c.elim (fun _ => default) Prod.snd)
  snd := Sum.elim (fun x => (a.G x.1).second T (a.S x.1) x.2) fun x => (D x.1).snd x.2
  rest F G := (∃ e w f c, F = a.pieceWin D (some (e, .inr w)) c ∩ ((a.G e).common (.inr w) ∪ T.leaf f) ∧
    G = a.pieceCoefWin D (some (e, .inr w)) c) ∨ ∃ c, (D c).rest F G

/-- The data of Construction 23.33: for each left component of each origin a row scheme, whose base is the window of the
component, with cuts for the pads of its columns; and the windows `β` of the right components. -/
structure Top (T : PadTree X) (O I I' Name Col Mask : Type) : Type where
  G : O → I → Rows X Name Col Mask
  S : O → I → Col → T.Node → Finset X
  β : O → I' → Finset X

/-- The tasks of an origin, each of which gets a split mask: a product in the row of a left component, a right
component, and a side. -/
abbrev TopTask (I I' Name Col Node : Type) : Type := (I × (Name ⊕ Col × Node)) × I' × F2

/-- The top symbols of an origin. For each left component they are the masks and own factors of its row, and the masks ζ
in the pads of the columns. -/
abbrev TopSymbol (I Name Col Mask Leaf : Type) : Type := I × (Mask ⊕ (Name ⊕ Col) ⊕ Col × Leaf)

namespace Top
variable {T : PadTree X} {O I I' Name Col Mask : Type} (a : Top T O I I' Name Col Mask)

/-- The base of each scheme lies in its own windows and its common windows. -/
structure Good : Prop where
  base_own : ∀ o i y, (a.G o i).base ⊆ (a.G o i).own y
  base_common : ∀ o i y, (a.G o i).base ⊆ (a.G o i).common y

/-- The window of the first factor f = R P_ξ of a product in the row of a left component. -/
def first (o : O) (x : I × (Name ⊕ Col × T.Node)) : Finset X :=
  (a.G o x.1).own (Rows.row x.2) ∩ (a.G o x.1).firstWin T (a.S o x.1) x.2

/-- The further window of the coefficient P_ξ in that factor. -/
def firstCoefWin (o : O) (x : I × (Name ⊕ Col × T.Node)) : Finset X := (a.G o x.1).firstBaseWin T x.2

/-- The window of the second factor g = Q_ξ of that product. -/
def second (o : O) (x : I × (Name ⊕ Col × T.Node)) : Finset X := (a.G o x.1).second T (a.S o x.1) x.2

/-- The windows and classes of the top symbols, as in the table of Construction 23.33. -/
def own (κ : DrawRole → Cl) (o : O) : Symbols X (TopSymbol I Name Col Mask T.Leaf) Cl where
  win
    | (i, .inl m) => (a.G o i).mask m ∪ (a.G o i).base
    | (i, .inr (.inl y)) => (a.G o i).own y
    | (i, .inr (.inr x)) => (a.G o i).common (.inr x.1) ∪ T.leaf x.2
  cl
    | (_, .inl _) => κ .mask
    | (_, .inr (.inl _)) => κ .left
    | (_, .inr (.inr _)) => κ (.col true)

variable {Sy J Cp Kd : Type} (D : O → TopTask I I' Name Col T.Node → Draw X Cl Sy J Cp)

/-- The split masks `D` suit their tasks: their classes lie in `A`, they accept the cofactor g, their spaces contain the
product of f with the right component, and the two masks of a pair have the same space. -/
structure Fit (A : Set Cl) : Prop where
  cls : ∀ o c, (D o c).cls ⊆ A
  cof : ∀ o c, (D o c).cof ⊆ a.second o c.1
  win : ∀ o c, ∃ i, (D o c).maskF i ⊆ a.first o c.1 ∩ a.β o c.2.1
  space : ∀ o x j t, (D o (x, j, t)).maskF = (D o (x, j, 0)).maskF

/-- The symbolic sharing of Construction 23.33. The left factors are posted under rows, which leaves products f b g.
Each f b is then posted under two split masks with the cofactor g and opposite sides, whose shares are the shares of the
origin. -/
def share (κ : DrawRole → Cl) (A : Set Cl) (kind : Name ⊕ Col × T.Node → Kd) :
    Sharing X Cl O I I' (TopSymbol I Name Col Mask T.Leaf ⊕ TopTask I I' Name Col T.Node × Sy)
      (TopTask I I' Name Col T.Node × J) Cp Kd (TopTask I I' Name Col T.Node × Cp) where
  α o i := (a.G o i).base
  β := a.β
  sym o := ⟨Sum.elim (a.own κ o).win fun x => (D o x.1).sym.win x.2,
    Sum.elim (a.own κ o).cl fun x => (D o x.1).sym.cl x.2⟩
  cls := A ∪ .range κ
  side o x := (D o x.1).side x.2 + x.1.2.2
  fstF o x := (D o x.1).fstF x.2
  fstG o x := (D o x.1).fstG x.2
  snd o x := (D o x.1).snd x.2
  letter x := kind x.1.1.2
  comp x := x.1.2.1
  postF o x := (D o x.1).maskF x.2
  postG o x := (D o x.1).maskG x.2
  pad o i G := G = .univ ∨ ∃ y, G = (a.G o i).common y
  right o o' j F G :=
    (o' = o ∧ G = .univ ∧ ∃ i, (∃ m, F = ((a.G o i).mask m ∪ (a.G o i).base) ∩ a.β o j) ∨
      ∃ w f, F = (a.G o i).own (.inr w) ∩ ((a.G o i).common (.inr w) ∪ T.leaf f) ∩ a.β o j) ∨
    ∃ x' x, (o', x') ≠ (o, x) ∧ kind x'.2 = kind x.2 ∧ F = a.first o' x' ∩ a.β o' j ∩ a.second o x ∧
      G = a.firstCoefWin o' x' ∩ a.second o x
  free o o' F G := (o' = o ∧ ∃ c, (D o c).rest F G) ∨
    ∃ c i x, (o', c.1) ≠ (o, x) ∧ kind c.1.2 = kind x.2 ∧ F = (D o' c).maskF i ∩ a.second o x ∧
      G = (D o' c).maskG i ∩ a.second o x

end Top

end Pke.IndependentFactors
