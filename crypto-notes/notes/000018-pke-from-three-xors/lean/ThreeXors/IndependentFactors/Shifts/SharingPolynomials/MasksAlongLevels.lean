import ThreeXors.IndependentFactors.Share.ConditionsOnWindows
import ThreeXors.IndependentFactors.Share.WindowsOfOneRound
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.WindowsOfOneStep

/-! # Split masks and the sharing on a set system

Definition 23.24 and Constructions 23.29 and 23.33. The split masks (`Stair.draw`) are defined by recursion on their
height, along the filtration of a set system, and give the symbolic sharing (`Stair.share`). The cuts of all row schemes
lie in one fixed set, the staircase (`Stair.staircase`). Outside it, every table that comes from a key is blind to the
set of two nodes, so the windows of coefficients never conflict. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Finset

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X]

/-- Staircase data (Definition 23.24): descent data, and a partition with one part for each stage. The conditions on
them are in `Stair.Sound`. -/
structure Stair (σ : System Nd C X) : Type 1 extends Fall σ where
  part : C.Part
  cell : ℕ → C.Cell

namespace Stair
variable {σ : System Nd C X} (F : Stair σ)

/-- The literal of the part of the stage `k`. -/
def step (k : ℕ) : Lit Nd C := .part true F.part (F.cell k)

/-- The staircase. Inside the part of the stage `k` it is the set `low k` of the filtration. -/
noncomputable def staircase : Finset X := (range F.Λ.B).biUnion fun k => σ.real (F.step k) ∩ F.Λ.low k

/-- The kind of a product of a row: 0 for an input, 1 for a gate, and 2 for a product in the pad of a column. -/
def kind {T : PadTree X} {V Jx Y : Type} : RowName T V Jx ⊕ Y → Fin 3 :=
  Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2

/-- The row scheme G_b(D, R, nm) of Section 23.6, on the mask system `T` with the base `D`. Its cuts lie in `R`, and are
chosen by the names `nm` in the codes of the stage `b`. -/
noncomputable def law (b : ℕ) (T : PadTree X) (D R : Finset X)
    (nm : RowName T F.V F.Jx ⊕ RowCol T F.V F.Jx × F.full.Node → C.Area → C.Chunk) :
    Rows X (RowName T F.V F.Jx) (RowCol T F.V F.Jx) (RowMask T F.V) :=
  rows T F.V F.Jx D ((R ∩ F.sign b true) \ D) fun y =>
    R ∩ F.sign b false ∩ σ.coded true (F.code b (kind (Y := Empty) (.inl y)).succ) (nm (.inl y))

/-- Two complementary sets, which keep the cuts of the two schemes of a stage apart. -/
noncomputable def split (b : ℕ) (e : Bool) : Finset X := σ.coded e (F.code b 0) fun _ => F.tag false

/-- The supports R⁺ and R⁻ of the two schemes in Construction 23.29, for the mask window `w` and the cofactor window
`be`. -/
noncomputable def room (b : ℕ) (w be : Finset X) (e : Bool) : Finset X :=
  (if e then be \ w else univ) ∩ F.Λ.low (b + 1) ∩ F.staircase ∩ F.split b e

/-- The submasks of a mask of height `b + 1`. -/
abbrev Child (b : ℕ) : Type := DrawChild (F.Row b) (F.Col b) (F.Mask b)

/-- The new shares of a mask of height `b + 1`. -/
abbrev Prod (b : ℕ) : Type := DrawProd (F.Row b) (F.Col b) F.full.Node

/-- The two schemes and the row ∗ of a mask of height `b + 1`, for the mask window `w` and the cofactor window `be`. -/
noncomputable def twin (b : ℕ) (w be : Finset X) (nm : F.Prod b → C.Area → C.Chunk) :
    Twin F.full (F.Row b) (F.Col b) (F.Mask b) where
  G e := F.law b (F.cut b) (w ∩ be) (F.room b w be e) fun x => nm (e, x)
  S e w ν := σ.coded true (F.code b 3) (nm (e, .inr (w, ν)))
  E := w ∩ be ∪ w ∩ F.Λ.low (b + 1)
  cof := be

/-- The symbols of a mask of height `b`. -/
def MaskSymbol : ℕ → Type
  | 0 => Unit
  | b + 1 => DrawOwn (F.Row b) (F.Col b) F.full.Leaf ⊕ F.Child b × MaskSymbol b

/-- The shares of a mask of height `b`. -/
def Pr : ℕ → Type
  | 0 => Empty
  | b + 1 => F.Prod b ⊕ F.Child b × Pr b

/-- The pieces of a mask of height `b`. -/
def Cp : ℕ → Type
  | 0 => Unit
  | b + 1 => RowPiece (F.Row b) (F.Col b) (F.Mask b) (Cp b)

noncomputable instance instFintypeSy : ∀ b, Fintype (F.MaskSymbol b)
  | 0 => inferInstanceAs (Fintype Unit)
  | b + 1 => have := instFintypeSy b; inferInstanceAs (Fintype (_ ⊕ _))

noncomputable instance instFintypePr : ∀ b, Fintype (F.Pr b)
  | 0 => inferInstanceAs (Fintype Empty)
  | b + 1 => have := instFintypePr b; inferInstanceAs (Fintype (_ ⊕ _))

noncomputable instance instFintypeCp : ∀ b, Fintype (F.Cp b)
  | 0 => inferInstanceAs (Fintype Unit)
  | b + 1 => have := instFintypeCp b; inferInstanceAs (Fintype (_ ⊕ _))

instance instInhabitedCp : ∀ b, Inhabited (F.Cp b)
  | 0 => ⟨()⟩
  | _ + 1 => ⟨.inl none⟩

variable {Cl : Type} (κ : ℕ × DrawRole → Cl)

/-- The split mask M_b(α, β, nm) of Construction 23.29, where α is `w` and β is `be`. It takes the place of a uniform
table blind to `w`. The class of a symbol is `κ` of its height and purpose. -/
noncomputable def draw : (b : ℕ) → (w be : Finset X) → (F.Pr b → C.Area → C.Chunk) →
    Draw X Cl (F.MaskSymbol b) (F.Pr b) (F.Cp b)
  | 0, w, be, _ => .base w be (κ (0, .mask))
  | b + 1, w, be, nm =>
    let a := F.twin b w be fun x => nm (.inl x)
    .step a (fun r => κ (b + 1, r)) (κ '' {i | i.1 ≤ b}) fun c =>
      draw b (a.rowWin c.1 ∪ F.maskNodes b c.2 \ F.Λ.low (b + 1)) (a.rowCof c.1) fun j => nm (.inr (c, j))

/-- The height at which a symbol is new, and its purpose. -/
def symbolRole : (b : ℕ) → F.MaskSymbol b → ℕ × DrawRole
  | 0, _ => (0, .mask)
  | b + 1, .inl (.inl (none, _)) => (b + 1, .left)
  | b + 1, .inl (.inl (some _, _)) => (b + 1, .shared)
  | b + 1, .inl (.inr (e, _)) => (b + 1, .col e)
  | b + 1, .inr x => symbolRole b x.2

/-- The side of a share. -/
def side : (b : ℕ) → F.Pr b → F2
  | b + 1, .inl x => if x.1 then 0 else 1
  | b + 1, .inr x => side b x.2 + if Twin.rowLaw x.1.1 then 0 else 1

/-- The kind of a share. -/
noncomputable def shareKind : (b : ℕ) → F.Pr b → Fin 3
  | _ + 1, .inl x => kind x.2
  | b + 1, .inr x => shareKind b x.2

section Top

/-- The common factors outside the columns, in a row scheme on the whole tree. -/
abbrev TopRow : Type := RowName F.full F.V F.Jx

/-- The columns of a row scheme on the whole tree. -/
abbrev TopCol : Type := RowCol F.full F.V F.Jx

/-- The masks of a row on the whole tree. -/
abbrev TopMask : Type := RowMask F.full F.V

variable (n : ℕ) (I I' : Type)

/-- The products in the rows of the left components `I`. -/
abbrev TopProd : Type := I × (F.TopRow ⊕ F.TopCol × F.full.Node)

/-- The tasks of an origin with the left components `I` and the right components `I'`. -/
abbrev Task : Type := TopTask I I' F.TopRow F.TopCol F.full.Node

/-- The symbols of an origin: the top symbols, and those of the split masks of its tasks. -/
abbrev OriginSymbol : Type := TopSymbol I F.TopRow F.TopCol F.TopMask F.full.Leaf ⊕ F.Task I I' × F.MaskSymbol n

/-- The shares of an origin: a task and a share of its split mask. -/
abbrev Out : Type := F.Task I I' × F.Pr n

/-- The posts of an origin in the aggregates of the three kinds: a task and a piece of its split mask. -/
abbrev Post : Type := F.Task I I' × F.Cp n

variable {I I'} {O : Type} (α : O → I → Finset X) (β : O → I' → Finset X) (nt : O × F.TopProd I → C.Area → C.Chunk)
  (nm : O × F.Out n I I' → C.Area → C.Chunk)

/-- The row schemes that hide the left components. They use the whole tree and the codes of the stage `n`, with the
staircase as their support. -/
noncomputable def top : Top F.full O I I' F.TopRow F.TopCol F.TopMask where
  G o i := F.law n F.full (α o i) F.staircase fun x => nt (o, i, x)
  S o i w ν := σ.coded true (F.code n 3) (nt (o, i, .inr (w, ν)))
  β := β

/-- The symbolic sharing of Construction 23.33, with split masks of height `n`. Here `nt` names the products of the rows
and `nm` names the shares. -/
noncomputable def share : Sharing X Cl O I I' (F.OriginSymbol n I I') (F.Out n I I') (F.Cp n) (Fin 3) (F.Post n I I') :=
  let a := F.top n α β nt
  a.share (fun o c => F.draw κ n (a.first o c.1 ∩ β o c.2.1) (a.second o c.1) fun j => nm (o, c, j))
    (fun r => κ (n + 1, r)) (κ '' {i | i.1 ≤ n}) kind

/-- The height and purpose of a symbol of an origin. The top symbols count as height `n + 1`. -/
def originSymbolRole : F.OriginSymbol n I I' → ℕ × DrawRole
  | .inl (_, .inl _) => (n + 1, .mask)
  | .inl (_, .inr (.inl _)) => (n + 1, .left)
  | .inl (_, .inr (.inr _)) => (n + 1, .col true)
  | .inr x => F.symbolRole n x.2

/-- The side of a share of an origin. The two tasks of a pair have opposite sides. -/
def outSide (j : F.Out n I I') : F2 := F.side n j.2 + j.1.2.2

/-- The kind of a share of an origin. -/
noncomputable def outKind (j : F.Out n I I') : Fin 3 := F.shareKind n j.2

end Top

/-- The pool of the staircase data: the literals of the stages up to `n`, and those of the parts. -/
def Own (n : ℕ) (l : Lit Nd C) : Prop := F.OwnBelow (n + 1) l ∨ ∃ k, l = F.step k

end Stair

end Pke.IndependentFactors
