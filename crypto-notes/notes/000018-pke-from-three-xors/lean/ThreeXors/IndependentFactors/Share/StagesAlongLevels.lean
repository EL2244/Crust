import ThreeXors.IndependentFactors.Share.PostingLeftFactor
import ThreeXors.IndependentFactors.Share.SpacesOfOneStep
import ThreeXors.Pads.Tree.TruncatedTree
import ThreeXors.ThinTables.Windows.ChainOfLevels
import ThreeXors.ThinTables.Windows.NamesOfFixedLength

/-! # The sharing along the filtration

Definition 20.21, Construction 20.22 and Definition 20.24. Stage b passes from the set `low (b + 1)` of the filtration
to the smaller set `low b`. It makes a reset (`padded`), shrinks the left windows (`shrunk`), and makes one step with
the rows of a truncated tree (`arrays`). What is left over goes to the stage below (`next`). After the last stage it is
thin, and goes into the remainder.

The whole sharing, which the paper calls the descent, is `Fall.fall`. Cross terms are kept thin by cutting every product
along the set of its own name. The paper gets the names by counting, and here they are explicit words. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- Distinct words of length `l` for the left components, and for the right components. In the paper's terms, the family
has exponent `l`. -/
structure Pairs.Names {X : Type} (P : Pairs X) (H : Type) (l : ℕ) : Type where
  left : Naming P.A H l
  right : Naming P.B H l

/-- A sharing with the lists of **Definition 20.24**: its posts, a mark for each aggregate and a kind for each share.
They sort the windows into a bounded number of groups. The shares and the posts also have words of length `l`, which
bounds their number. -/
structure Listed {X : Type} (P : Pairs X) (Cl H : Type) (l : ℕ) : Type 1 extends Share P where
  /-- An aggregate belongs either to a class of `P`, or to a stage and one of the seven classes that the stage
  creates. -/
  mark : L → Cl ⊕ ℕ × Option (Fin 3 × Bool)
  /-- The posts, each of which has an aggregate `letter` and a window `postWin`. -/
  Post : Type
  [finPost : Fintype Post]
  letter : Post → L
  postWin : Post → Finset X
  /-- The stage, the type and the sign of a share. -/
  kind : J → ℕ × Fin 3 × Bool
  nameJ : Naming J H l
  namePost : Naming Post H l

attribute [instance] Listed.finPost

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X]

/-- **Definition 20.21,** descent data. They consist of a filtration, the index sets for pads and rows, five sources for
each stage, a fixed region, and words of length `m` for the nodes and the index sets. -/
structure Fall (σ : System Nd C X) : Type 1 where
  /-- The filtration. -/
  Λ : Levels σ
  /-- `J` indexes the products of a pad at one node, `V` the hidden bits of the hint problem, and `Jx` the gates of one
  item. -/
  (J V Jx : Type)
  [finJ : Fintype J] [finV : Fintype V] [finJx : Fintype Jx]
  /-- The length of the key of a pad. -/
  lam : ℕ
  /-- The four region codes of a stage: one for the reset, and one for each type of share. -/
  code : ℕ → Fin 4 → C.Region
  /-- The bipartition of a stage. -/
  half : ℕ → C.Plain
  /-- The number of regions. They are numbered by `area`, so that a word can be read as a name. -/
  k : ℕ
  area : C.Area ≃ Fin k
  /-- The fixed region, in which a name is read unless it has to be told from another name. -/
  area₀ : C.Area
  /-- Two different chunks, with which words record a choice between two cases. -/
  tag : Bool ↪ C.Chunk
  /-- The length of the four basic families of words. -/
  m : ℕ
  wordNd : Naming Nd C.Chunk m
  wordJ : Naming J C.Chunk m
  wordV : Naming V C.Chunk m
  wordJx : Naming Jx C.Chunk m

attribute [instance] Fall.finJ Fall.finV Fall.finJx

namespace Fall

variable {σ : System Nd C X} (F : Fall σ) (b : ℕ) (P : Pairs X)

/-- The mask system of the whole tree, which supplies the pads. -/
noncomputable abbrev full : PadTree X := σ.padTree F.J σ.last F.lam

/-- The mask system for the rows of stage `b`: the tree, truncated at the depth where its paths enter `low (b + 1)`. -/
noncomputable abbrev cut : PadTree X := σ.padTree F.J (F.Λ.dep (b + 1)) F.lam

/-- The keyed common factors of a row scheme of stage `b`. -/
abbrev Row : Type := RowName (F.cut b) F.V F.Jx

/-- The uniform common factors of a row scheme of stage `b`, one for each wire. -/
abbrev Col : Type := RowCol (F.cut b) F.V F.Jx

/-- The masks in a row of stage `b`. -/
abbrev Mask : Type := RowMask (F.cut b) F.V

/-- The products in the pads of the left components. They are the origins after the reset. -/
abbrev Pad : Type := P.A × F.full.Node

/-- A product of a pad and a right component of the same origin. These pairs, the paper's ξ, are the left components on
which the step works. -/
abbrev Comp : Type := {x : F.Pad P × P.B // P.orgA x.1.1 = P.orgB x.2}

/-- The shares of the stage that belong to keyed common factors. They have the types 0 and 1. -/
abbrev Keyed : Type := (F.Comp P × F2) × Bool × F.Row b

/-- The shares of the stage that belong to the pads of uniform common factors. They have the type 2. -/
abbrev Opened : Type := (F.Comp P × F2) × Bool × F.Col b × F.full.Node

/-- Everything that gets a name at this stage: the products of the reset and the shares. These are also the origins of
the stage below. -/
abbrev Name : Type := F.Pad P ⊕ F.Keyed b P ⊕ F.Opened b P

variable (nm : F.Name b P → C.Area → C.Chunk)

/-- The set of the name of `y` in the region code number `r` of the stage, or its complement if `s = false`. -/
noncomputable def named (s : Bool) (r : Fin 4) (y : F.Name b P) : Finset X := σ.coded s (F.code b r) (nm y)

/-- The half with the sign `s` of the bipartition of the stage. -/
noncomputable def sign (s : Bool) : Finset X := σ.real (.plain s (F.half b))

/-- The family after the reset, with each product of a pad cut by its name. Left and right are exchanged, so the factor
that depends on the data is now the left one. -/
noncomputable def padded : Pairs X := (P.reset F.full fun i ν => F.named b P nm false 0 (.inl (i, ν))).flip

/-- The left windows after the reset. -/
noncomputable def left (c : F.Comp P) : Finset X := (F.padded b P nm).α c

/-- The right windows after the reset. -/
noncomputable def right (x : F.Pad P) : Finset X := (F.padded b P nm).β x

/-- The common part D(ξ) of a left window and its right window. It is the base of the row schemes. -/
noncomputable def base (c : F.Comp P) : Finset X := F.left b P nm c ∩ F.right b P nm c.1.1

/-- The family to which the step is applied. Outside `low (b + 1)`, a left window keeps only what it has in common with
its right window. -/
noncomputable def shrunk : Pairs X :=
  (F.padded b P nm).shrink (fun c => F.base b P nm c ∪ F.left b P nm c ∩ F.Λ.low (b + 1)) (F.right b P nm)

/-- The supports R(ξ, ±) of the two row schemes. They are the parts of `low (b + 1)` that lie only in the right window
(`true`) or only in the left window (`false`). -/
noncomputable def room (c : F.Comp P) : Bool → Finset X
  | true => (F.right b P nm c.1.1 \ F.left b P nm c) ∩ F.Λ.low (b + 1)
  | false => (F.left b P nm c \ F.right b P nm c.1.1) ∩ F.Λ.low (b + 1)

/-- The type of a keyed common factor is 0 if it belongs to an input and 1 if it belongs to a gate. -/
def rowKind : F.Row b → Fin 3 := Sum.elim (fun _ => 0) fun _ => 1

/-- The row schemes of the stage. The bipartition divides each support in two: one half is the set Σ of the scheme, and
the other holds its cuts, which are given by the names of the shares. -/
noncomputable def arrays : Arrays (F.shrunk b P nm) (F.Row b) (F.Col b) (F.Mask b) where
  G g e := rows (F.cut b) F.V F.Jx (F.base b P nm g.1) (F.room b P nm g.1 e ∩ F.sign b true) fun y =>
    F.room b P nm g.1 e ∩ F.sign b false ∩ F.named b P nm true (F.rowKind b y).succ (.inr (.inl (g, e, y)))
  T := F.full
  S g e w ν := F.named b P nm true 3 (.inr (.inr (g, e, w, ν)))

/-- The products that the stage leaves over for the stage below. -/
noncomputable def next : Pairs X := (F.arrays b P nm).next

/-- The type and the sign of a share. -/
def kind : F.Keyed b P ⊕ F.Opened b P → Fin 3 × Bool :=
  Sum.elim (fun x => (F.rowKind b x.2.2, x.2.1)) fun x => (2, x.2.1)

/-- The seven classes of the origins of the stage below: one for the products of the reset, and one for each type and
sign of a share. -/
def nextClass : F.Name b P → Option (Fin 3 × Bool) := Sum.elim (fun _ => none) fun x => some (F.kind b P x)

/-- **Construction 20.22,** stage `b` over a sharing `τ` of what it leaves over. -/
noncomputable def share (τ : Share (F.next b P nm)) {Cl : Type} [Fintype Cl] (cls : P.O → Cl) : Share P :=
  Share.reset (P := P) (T := F.full) (S := fun i ν => F.named b P nm false 0 (.inl (i, ν)))
    (Share.flip (P := F.padded b P nm) (Share.ofShrink (P := F.padded b P nm)
      (Share.step (a := F.arrays b P nm) τ fun _ => ()))) cls

section Words
variable {P} {l : ℕ} (N : P.Names C.Chunk l)

/-- The length of the words at the stage below, if they have length `l` at this one. -/
def grow (l : ℕ) : ℕ := 2 * l + 14 * F.m + 6

/-- A length that suffices for all the words of `b` stages, starting from the length `l`. -/
def width (b l : ℕ) : ℕ := 2 ^ b * (l + 14 * F.m + 8)

omit [Fintype Nd] in
/-- The words of the lower stages leave room for two more letters. -/
theorem width_grow (b l : ℕ) : F.width b (F.grow l) + 2 ≤ F.width (b + 1) l := by
  have := Nat.one_le_two_pow (n := b)
  simp only [width, grow, pow_succ]
  nlinarith

omit [Fintype Nd] in
/-- The words of the top stage fit within the length for all stages. -/
theorem grow_le (b l : ℕ) : F.grow l ≤ F.width (b + 1) l := by
  have := Nat.one_le_two_pow (n := b)
  simp only [width, grow, pow_succ]
  nlinarith

/-- One-letter words for the signs. -/
def wordBool : Naming Bool C.Chunk 1 := .ofEmbedding F.tag

/-- One-letter words for the bits. -/
def wordF2 : Naming F2 C.Chunk 1 := F.wordBool.comap ⟨fun t => decide (t = 1), by decide⟩

/-- Words for the products of a pad, in the tree truncated at depth `e`. -/
def wordNode (e : ℕ) : Naming (σ.padTree F.J e F.lam).Node C.Chunk (F.m + F.m) := (F.wordNd.subtype _).prod F.wordJ

/-- Words for the items of a row scheme. -/
def wordItem : Naming (Item (F.cut b) F.V) C.Chunk (4 * F.m) :=
  ((F.wordV.prod F.wordV).prod (F.wordNode _)).pad (F.tag false) (by omega)

/-- Words for the keyed common factors. -/
def wordRow : Naming (F.Row b) C.Chunk (7 * F.m + 1) :=
  (Naming.sum F.tag (F.wordItem b) (((F.wordItem b).prod F.wordJx).prod (F.wordNode _))).pad (F.tag false) (by omega)

/-- Words for the uniform common factors. -/
def wordCol : Naming (F.Col b) C.Chunk (5 * F.m + 1) :=
  (Naming.sum F.tag (F.wordV.prod F.wordV) ((F.wordItem b).prod F.wordJx)).pad (F.tag false) (by omega)

/-- Words for the masks of a row. -/
def wordMask : Naming (F.Mask b) C.Chunk (5 * F.m + 1) :=
  (Naming.prod (F.wordNd.subtype _) ((F.wordItem b).option F.tag)).pad (F.tag false) (by omega)

/-- Words for the products of the reset. -/
def wordPad : Naming (F.Pad P) C.Chunk (l + (F.m + F.m)) := N.left.prod (F.wordNode _)

/-- Words for the left components after the reset. -/
def wordComp : Naming (F.Comp P) C.Chunk (2 * l + 2 * F.m) :=
  (((F.wordPad N).prod N.right).subtype _).pad (F.tag false) (by omega)

/-- Words for the shares of the stage. -/
def wordProd : Naming (F.Keyed b P ⊕ F.Opened b P) C.Chunk (2 * l + 9 * F.m + 4) :=
  (Naming.sum F.tag (((F.wordComp N).prod F.wordF2).prod (F.wordBool.prod (F.wordRow b)))
    (((F.wordComp N).prod F.wordF2).prod (F.wordBool.prod ((F.wordCol b).prod (F.wordNode _))))).pad (F.tag false)
    (by omega)

/-- Words for the products of the reset and the shares together. -/
def wordName : Naming (F.Name b P) C.Chunk (F.grow l) :=
  (Naming.sum F.tag (F.wordPad N) (F.wordProd b N)).pad (F.tag false) (by unfold grow; omega)

/-- The names of the stage. A word becomes a name by putting one of its letters in each region. -/
def name : F.Name b P → C.Area → C.Chunk := (F.wordName b N).toName F.area (F.tag false)

/-- Words for the components of the products that are left over. -/
def nextNames (nm : F.Name b P → C.Area → C.Chunk) : (F.next b P nm).Names C.Chunk (F.grow l) where
  left := (Naming.prod (Naming.sum F.tag ((F.wordComp N).prod F.wordF2) (F.wordProd b N)) (F.wordMask b)).pad
    (F.tag false) (by unfold grow; omega)
  right := F.wordName b N

/-- Stage `b` over `τ` with its lists. The posts are those of the reset, those of the step, and those of `τ`. -/
noncomputable def stage (N : P.Names C.Chunk l) (nm : F.Name b P → C.Area → C.Chunk)
    (τ : Listed (F.next b P nm) (Option (Fin 3 × Bool)) C.Chunk (F.width b (F.grow l))) {Cl : Type} [Fintype Cl]
    (cls : P.O → Cl) : Listed P Cl C.Chunk (F.width (b + 1) l) where
  toShare := F.share b P nm τ.toShare cls
  mark := Sum.map id (Sum.elim (fun _ => (b, none)) fun t => (τ.mark t).elim (b, ·) id)
  Post := P.A ⊕ F.Comp P ⊕ τ.Post
  letter := Sum.map (fun i => cls (P.orgA i)) (Sum.map (fun _ => ()) τ.letter)
  postWin := Sum.elim P.α (Sum.elim (F.shrunk b P nm).α τ.postWin)
  kind := Sum.elim (fun x => (b, F.kind b P x)) τ.kind
  nameJ := (Naming.sum F.tag (F.wordProd b N) τ.nameJ).pad (F.tag false) (by
    have := F.width_grow b l; have := F.grow_le b l; unfold grow at *; omega)
  namePost := (Naming.sum F.tag N.left (Naming.sum F.tag (F.wordComp N) τ.namePost)).pad (F.tag false) (by
    have := F.width_grow b l; have := F.grow_le b l; unfold grow at *; omega)

end Words

/-- **Definition 20.24,** the descent through the stages below `b`. It ends with the trivial sharing. -/
noncomputable def fall : (b : ℕ) → {P : Pairs X} → {l : ℕ} → P.Names C.Chunk l → {Cl : Type} → [Fintype Cl] →
    (P.O → Cl) → Listed P Cl C.Chunk (F.width b l)
  | 0, P, _, _, _, _, _ =>
    { toShare := .trivial P, Post := Empty, letter := id, postWin := nofun, kind := nofun, mark := nofun
      nameJ := (Naming.ofSubsingleton (α := Empty)).pad (F.tag false) (Nat.zero_le _)
      namePost := (Naming.ofSubsingleton (α := Empty)).pad (F.tag false) (Nat.zero_le _) }
  | b + 1, P, _, N, _, _, cls =>
    F.stage b N (F.name b N) (fall b (F.nextNames b N (F.name b N)) (F.nextClass b P)) cls

end Fall

end Pke.IndependentFactors
