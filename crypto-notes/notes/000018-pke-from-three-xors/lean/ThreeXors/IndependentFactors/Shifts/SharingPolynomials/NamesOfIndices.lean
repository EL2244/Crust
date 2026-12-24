import ThreeXors.IndependentFactors.Share.CountingAggregatesAndRows
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.MasksAlongLevels

/-! # Words for the indices of the sharing

The counting of Lemma 23.30(c), done by giving each index set an injection into the words of a fixed length over the
chunks (`Naming`). The words serve both as names and as bounds on sizes. The basic index sets have words of length `m`,
and each step of a split mask adds `14 * m + 7`, the exponent of the paper's M₀. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X}

namespace Fall
variable (F : Fall σ) (e : ℕ)

/-- The mask system on the tree truncated at the depth `e`. -/
noncomputable abbrev tree : PadTree X := σ.padTree F.J e F.lam

/-- Words for the leaves of the truncated tree. -/
def wordTreeLeaf : Naming (F.tree e).Leaf C.Chunk F.m := F.wordNd.subtype _

/-- Words for the items of its row scheme. -/
def wordTreeItem : Naming (Item (F.tree e) F.V) C.Chunk (4 * F.m) :=
  ((F.wordV.prod F.wordV).prod (F.wordNode e)).pad (F.tag false) (by omega)

/-- Words for the common factors outside the columns. -/
def wordTreeRow : Naming (RowName (F.tree e) F.V F.Jx) C.Chunk (7 * F.m + 1) :=
  (Naming.sum F.tag (F.wordTreeItem e) (((F.wordTreeItem e).prod F.wordJx).prod (F.wordNode e))).pad
    (F.tag false) (by omega)

/-- Words for the columns. -/
def wordTreeCol : Naming (RowCol (F.tree e) F.V F.Jx) C.Chunk (5 * F.m + 1) :=
  (Naming.sum F.tag (F.wordV.prod F.wordV) ((F.wordTreeItem e).prod F.wordJx)).pad (F.tag false) (by omega)

/-- Words for the masks of a row. -/
def wordTreeMask : Naming (RowMask (F.tree e) F.V) C.Chunk (5 * F.m + 1) :=
  ((F.wordTreeLeaf e).prod ((F.wordTreeItem e).option F.tag)).pad (F.tag false) (by omega)

/-- Words for all common factors. -/
def treeCommon : Naming (RowName (F.tree e) F.V F.Jx ⊕ RowCol (F.tree e) F.V F.Jx) C.Chunk (7 * F.m + 2) :=
  (Naming.sum F.tag (F.wordTreeRow e) (F.wordTreeCol e)).pad (F.tag false) (by omega)

/-- Words for the products of a row, with the pads of the columns expanded. -/
def wordTreeProd :
    Naming (RowName (F.tree e) F.V F.Jx ⊕ RowCol (F.tree e) F.V F.Jx × F.full.Node) C.Chunk (7 * F.m + 2) :=
  (Naming.sum F.tag (F.wordTreeRow e) ((F.wordTreeCol e).prod (F.wordNode _))).pad (F.tag false) (by omega)

end Fall

namespace Stair
variable (F : Stair σ)

/-- Words for the submasks of a step. -/
def wordChild (b : ℕ) : Naming (F.Child b) C.Chunk (12 * F.m + 5) :=
  (((F.wordBool.prod (F.treeCommon _)).option F.tag).prod (F.wordTreeMask _)).pad (F.tag false) (by omega)

/-- Words for the new shares of a step. -/
def wordStepProd (b : ℕ) : Naming (F.Prod b) C.Chunk (7 * F.m + 3) :=
  (F.wordBool.prod (F.wordTreeProd _)).pad (F.tag false) (by omega)

/-- Words for the new symbols of a step. -/
def wordOwn (b : ℕ) : Naming (DrawOwn (F.Row b) (F.Col b) F.full.Leaf) C.Chunk (14 * F.m + 6) :=
  (Naming.sum F.tag (((F.treeCommon _).option F.tag).prod (F.treeCommon _))
    (F.wordBool.prod ((F.wordTreeCol _).prod (F.wordTreeLeaf _)))).pad (F.tag false) (by omega)

/-- The length of the words for a split mask of height `b`. -/
def height (b : ℕ) : ℕ := b * (14 * F.m + 7)

omit [Fintype Nd] in
theorem height_succ (b : ℕ) : F.height (b + 1) = F.height b + (14 * F.m + 7) := Nat.succ_mul ..

/-- Words for the symbols of a split mask. -/
def wordMaskSymbol : ∀ b, Naming (F.MaskSymbol b) C.Chunk (F.height b)
  | 0 => (Naming.ofSubsingleton (α := Unit)).pad (F.tag false) (Nat.zero_le _)
  | b + 1 => (Naming.sum F.tag (F.wordOwn b) ((F.wordChild b).prod (wordMaskSymbol b))).pad (F.tag false)
    (by rw [height_succ]; omega)

/-- Words for the shares of a split mask. -/
def wordMaskShare : ∀ b, Naming (F.Pr b) C.Chunk (F.height b)
  | 0 => (Naming.ofSubsingleton (α := Empty)).pad (F.tag false) (Nat.zero_le _)
  | b + 1 => (Naming.sum F.tag (F.wordStepProd b) ((F.wordChild b).prod (wordMaskShare b))).pad (F.tag false)
    (by rw [height_succ]; omega)

/-- Words for the pieces of a split mask. -/
def wordMaskPiece : ∀ b, Naming (F.Cp b) C.Chunk (F.height b)
  | 0 => (Naming.ofSubsingleton (α := Unit)).pad (F.tag false) (Nat.zero_le _)
  | b + 1 => (Naming.sum F.tag ((F.treeCommon _).option F.tag)
    (((F.wordTreeMask _).option F.tag).prod (wordMaskPiece b))).pad (F.tag false) (by rw [height_succ]; omega)

/-- Words for the columns on the whole tree. -/
def wordTopCol : Naming F.TopCol C.Chunk (5 * F.m + 1) := F.wordTreeCol _

/-- A length that suffices for all indices of an origin, when the split masks have height `n` and the components of the
data have words of length `l`. -/
def len (n l : ℕ) : ℕ := (n + 1) * (14 * F.m + 7) + 2 * l

omit [Fintype Nd] in
theorem len_eq (n l : ℕ) : F.len n l = F.height n + (14 * F.m + 7) + 2 * l := by rw [← height_succ]; rfl

variable (n : ℕ) {I I' : Type} {l : ℕ} (N : Naming I C.Chunk l) (N' : Naming I' C.Chunk l)

omit N N' in
/-- The factor by which one step multiplies the advantage is at most the number of words of length `len`. -/
theorem card_child_le (b l : ℕ) :
    Fintype.card (F.Child b) + Fintype.card (F.Col b) + 1 ≤ Fintype.card C.Chunk ^ F.len n l := by
  simpa only [Fintype.card_option, Fintype.card_sum] using
    (((Naming.sum F.tag (F.wordChild b) (F.wordTreeCol _)).option F.tag).pad (k := F.len n l) (F.tag false)
      (by rw [len_eq]; omega)).card_le

end Stair

end Pke.IndependentFactors
