import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ProgramsAndSites
import ThreeXors.IndependentFactors.Shifts.Reduction.SettingAndColors
import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.OpeningAtManyNames

/-! # Wires, unknown terms and roots (Sections 26.4 and 26.5)

The reduction lists every possible form of an unknown term in advance. Which forms occur depends on windows, and windows
depend on names, so this file defines the objects without any conditions. A `Ledger` names them all, which fixes their
windows (`rootWin`, `wireWin`). The file `ValidErrorTerms` then keeps those that fit.

The code and the paper use different words:
- `Sel`: junta; `Payee`: unknown; `Debt`: unknown term; `Head`: its header; `Final`: terminal
- `Use`: batch; `Tg`: bin; `Bin`: category (not bin); `Ent`: record; `Pl`: planting
- `Node`: vertex of the forest; `Owner`: holder; `Letter` and `Seed`: aggregate
- in the names of fields, chain: track; slot: frame pair; kind: format; id: the number of a reference label -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical

variable (T : Setting)

/-- A junta (Definition 26.11): a function of the hidden bits, with a support. That it reads only its support is
required by `IsSel`. -/
structure Sel : Type where
  /-- The support. -/
  S : Finset T.V
  /-- The function. -/
  f : T.Vec → F2

/-- An item (Definition 26.15), one summand of a table planted at the inputs. -/
structure Item : Type where
  /-- The name of its bin in a noise product. -/
  y : T.ProductName
  /-- The side of the noise product. -/
  a : Bool
  /-- The key core. -/
  K : T.LitSet
  /-- The junta that selects one of its two trees. -/
  sel : Sel T

/-- The leaves (Definition 26.16), which index the tables that the circuit decrypts. -/
inductive Leaf : Type
  /-- The vertex at the path `β` in the selected tree of an item. -/
  | tree (i : Item T) (β : T.Path)
  /-- The masked final table of the terminal at the inputs with the junta `s`, the frame `g` and the content `x`. -/
  | fin (s : Sel T) (g : Frame) (x : T.GridOf)
  /-- A candidate of the noise factors, for the input name `(c, v)`, a node pair and a side. -/
  | lane (c : LCont T.p T.Nd T.C) (v : T.V) (lam : Lane.Cores T.w T.J) (a : Bool)

/-- The wires of the garbled circuit (Definition 26.16). -/
inductive Wire : Type
  /-- A vertex above the leaves in the selected tree of an item. -/
  | node (i : Item T) (β : T.Path)
  /-- The selected table of a leaf. -/
  | leaf (l : Leaf T)
  /-- A gate: the wire `w` on level `e` of the decryption circuit for the leaf `l` and the assignment `b`. -/
  | slot (l : Leaf T) (b : Fin T.t → F2) (e : ℕ) (w : T.DecWire)

/-- The edges, which index the summands in the value of a wire. -/
inductive Edge : Type
  /-- Into a vertex: a linear monomial of the quadratic generator. -/
  | first (w : T.Cmp)
  /-- Into a vertex: a quadratic monomial of the type `ty`. -/
  | prod (ty : T.Ty) (w w' : T.Cmp)
  /-- Into a leaf: the output of the decryption circuit for the assignment `b`. -/
  | vec (b : Fin T.t → F2)
  /-- Into a gate: the product of two wires, where `none` stands for 1. -/
  | pair (w w' : Option T.DecWire)

/-- An unknown, the factor of an unknown term that the reduction cannot compute: a junta, or the product of two wires,
where `none` stands for 1. -/
inductive Payee : Type
  | pair (g : Bool → Option (Wire T))
  | sel (s : Sel T)

/-- A format (Definition 26.7): the features that unknown terms must share in order to be cancelled together. -/
structure BatchFormat : Type where
  /-- The grades of the carriers. -/
  dep : T.p.Ix → ℕ
  /-- The grades of the tags. -/
  depT : T.p.Ix → ℕ
  /-- The grade of the marks. -/
  grade : ℕ
  /-- The classes of the vertices that wait for pass 2. -/
  TM : Multiset T.Cl
  /-- The classes of the open vertices. -/
  TN : List T.Cl

/-- A batch (Definition 26.14). Its unknown terms are cancelled with the same gadgets and noise products. -/
structure Use : Type where
  /-- The track. -/
  chain : Fam T.R
  level : ℕ
  pass : ℕ
  /-- The frame pair. -/
  slot : Slot
  /-- The number of the reference label that the grids of the batch fit. -/
  id : ℕ
  /-- The format. -/
  kind : BatchFormat T

/-- The header of an unknown term (Definition 26.17), which is everything but its open vertices. -/
structure Head : Type where
  /-- The batch. -/
  use : Use T
  /-- The unknown. -/
  pay : Payee T
  /-- The carrier, whose set lies in the windows of all known factors. -/
  Y : T.Carriers
  /-- A grid that, with the next two terms, describes the larger windows of the datum. -/
  ka : T.GridOf
  /-- The term for the windows of the vertices in the datum (`Ledger.beSet`). -/
  be : T.LitSet
  /-- The term of marks for the windows of its coefficients (`Ledger.muSet`). -/
  mu : T.LitSet

/-- A bin (Definition 26.15): a carrier and an unknown. A batch gathers its unknown terms into a few products for each
bin. -/
abbrev Tg : Type := T.Carriers × Payee T

/-- A terminal (Definition 26.15), the place of a final table. -/
structure Final : Type where
  /-- The track. -/
  chain : Fam T.R
  level : ℕ
  /-- The unknown. -/
  pay : Payee T
  /-- The frame. -/
  g : Frame
  /-- The final content, to whose set the table is blind. -/
  x : T.GridOf

/-- Indices for the components of the left factors of a renaming. -/
abbrev RComp : Type := CutLaw.Renaming.Comp T.law

/-- The roots of the forest (Definition 26.17). Each stands for a pseudorandom table that the reduction draws and can
open into a tree. -/
inductive Root : Type
  /-- The summand with the window `o` in the known table `V` of the noise factor `l`. -/
  | cell (l : Lane T.p) (V : Noise.Sym) (o : T.Ix)
  /-- A summand of the table m_g. -/
  | real (g : Frame) (o : T.Ix)
  /-- A summand of the copy of m_g for the track `h`. -/
  | copy (h : Fam T.R) (g : Frame) (o : T.Ix)
  /-- A summand of the shift of the first component. -/
  | shift (o : T.Ix)
  /-- The table of a link of the noise factors. -/
  | lane (v : HelperIndex T.p T.Nd T.C) (β : Option F2) (lam : Lane.Cores T.w T.J)
  /-- A planted root, for the name `y` of a bin, a side, a key core and a bit. -/
  | rek (y : T.ProductName) (a : Bool) (K : T.LitSet) (e : F2)
  /-- A root in the renaming of `(r, β)` as open vertex number `j`, for one step along a string. -/
  | ren (u : Use T) (j : ℕ) (r : Root) (β : T.Path) (st : Step (T.m u.pass)) (ty : T.Ty) (h : RComp T)
  /-- A root of the normal form, for the unknown term `(d, N)`, a choice `τ` of types and a near carrier `Y`. -/
  | nrm (d : Head T) (N : List (Root × T.Path)) (τ : List (Option T.Ty)) (Y : T.Carriers)
    (h : List (T.LitSet × RComp T))
  /-- A symbol in the sharing of a bin. -/
  | shr (u : Use T) (ty : T.Ty) (y : Tg T) (i : (T.stair u.pass).OriginSymbol T.ht T.Short T.NodeSets)
  /-- The root under which the piece `c` of the share `j` is posted. -/
  | cp (u : Use T) (ty : T.Ty) (y : Tg T) (j : (T.stair u.pass).Out T.ht T.Short T.NodeSets)
    (c : (T.stair u.pass).Cp T.ht)

/-- A vertex: a root and a path below it. -/
abbrev Node : Type := Root T × T.Path

/-- An unknown term (Definition 26.17): a header and the list of its open vertices. -/
abbrev Debt : Type := Head T × List (Node T)

variable {T}

/-- The track and level that receive the induced terms of the track `h`, level `e` and pass `i` (Definition 26.3). From
a gate they go one level down, and from the inputs to the top. -/
def below (h : Fam T.R) (e i : ℕ) : Fam T.R × ℕ :=
  match h with
  | .inp => (.tree (Fin.ofNat _ i) T.L₀.bodd, T.L₀)
  | .gate p => if e = 1 then (.inp, 0) else (.gate !p, e - 1)
  | .tree j p => if e = T.E + 2 then (.gate !p, e - 1) else (.tree j !p, e - 1)
  | .item => (.item, 0)

/-- The track-level pairs (Definition 26.3). The inputs lie on level 0, then come the gates that decrypt, and then those
that rebuild the selected trees. Neighboring levels have different tracks. -/
def IsStage : Fam T.R → ℕ → Prop
  | .inp, e => e = 0
  | .gate p, e => 1 ≤ e ∧ e ≤ T.E + 1 ∧ p = e.bodd
  | .tree _ p, e => T.E + 2 ≤ e ∧ e ≤ T.L₀ ∧ p = e.bodd
  | .item, _ => False

/-- The class to which a root belongs. -/
def Root.cls : Root T → RC T.R
  | .cell l V _ => .cell V l.2 (below l.1.chain l.1.level l.1.pass).1
  | .real .. => .real
  | .copy h .. => .copy h
  | .shift _ => .shift
  | .lane .. => .lane
  | .rek y a _ _ => if y.plane.chain = .inp then .item y.plane.pass a
      else .rek y.plane.chain y.plane.pass a (below y.plane.chain y.plane.level y.plane.pass).1
  | .ren u j _ _ st .. => .ren u.chain u.pass j st.parent.1.length.bodd
  | .nrm d .. => .nrm d.use.chain d.use.pass
  | .shr u _ _ i => .shr u.pass ((T.stair u.pass).originSymbolRole T.ht i)
  | .cp u .. => .cp u.pass

/-- The class of a vertex: that of its root, and the roles along its path. -/
def Node.cl (ν : Node T) : T.Cl := (ν.1.cls, ν.2.map Prod.fst)

/-- The root of the tree that an item uses when its junta has the value `e`. -/
def Item.root (i : Item T) (e : F2) : Root T := .rek i.y i.a i.K e

/-- `b` is an assignment to the support of the junta, written by places and padded with zeros. -/
def Sel.Cube (s : Sel T) (b : Fin T.t → F2) : Prop := ∀ i, places s.S T.t i = none → b i = 0

/-- The hidden bits that have the values `b` on the support of the junta, and are 0 elsewhere. -/
noncomputable def Sel.vec (s : Sel T) (b : Fin T.t → F2) : T.Vec := fun v => ∑ i with places s.S T.t i = some v, b i

/-- The assignment that the hidden bits `c` give to the support of the junta. -/
noncomputable def Sel.at (s : Sel T) (c : T.Vec) : Fin T.t → F2 := fun i => (places s.S T.t i).elim 0 c

/-- The junta whose value is the hidden bit at `v`. -/
def Sel.bit (v : T.V) : Sel T := ⟨{v}, fun c => c v⟩

/-- The junta that tests whether two juntas have the values `e` and `e'`. -/
noncomputable def Sel.both (s : Sel T) (e : F2) (s' : Sel T) (e' : F2) : Sel T :=
  ⟨s.S ∪ s'.S, fun c => if s.f c = e ∧ s'.f c = e' then 1 else 0⟩

/-- The junta that selects one of the two tables of a leaf. -/
def Leaf.sel : Leaf T → Sel T
  | .tree i _ => i.sel
  | .fin s .. => s
  | .lane _ v .. => .bit v

/-- Which of the keys in a label encrypts a leaf: one for the items of each pass, and a last one for all other
leaves. -/
def Leaf.part : Leaf T → Fin (T.R + 2)
  | .tree i _ => Fin.ofNat _ i.y.plane.pass
  | _ => Fin.last _

/-- The level of a wire. The decryption circuits end on level E, the leaves lie on level E + 1, and the trees above
that. -/
def Wire.level : Wire T → ℕ
  | .node _ β => T.L₀ - β.length
  | .leaf _ => T.E + 1
  | .slot _ _ e _ => e

/-- The tree wire that carries the vertex at the path `β` in the selected tree of an item. -/
def treeWire (i : Item T) (β : T.Path) : Wire T := if β.length < T.d₀ then .node i β else .leaf (.tree i β)

/-- The two tails of an edge into a wire, with `none` for the constant 1. -/
noncomputable def Wire.kid : Wire T → Edge T → Bool → Option (Wire T)
  | .node i β, .first w, z => bif z then none else some (treeWire i (β ++ [(none, w)]))
  | .node i β, .prod ty w w', z => some (treeWire i (β ++ [bif z then (some (ty, 1), w') else (some (ty, 0), w)]))
  | .leaf l, .vec b, z => if z = false ∧ l.sel.Cube b then some (.slot l b T.E .stop) else none
  | .slot l b (e + 1) _, .pair w w', z => (bif z then w' else w).map (.slot l b e)
  | _, _, _ => none

/-- The item and the path of a tree wire. -/
def Wire.tree : Wire T → Option (Item T × T.Path)
  | .node i β => some (i, β)
  | .leaf (.tree i β) => some (i, β)
  | _ => none

variable (T) in
/-- A naming (Definition 26.18). The conditions on it are in `Ledger.Named`. -/
structure Names : Type where
  /-- The name of a vertex. -/
  node : Node T → T.Chunks
  /-- The name of a vertex together with a bit string, used while it is being renamed. -/
  step : Node T → List Bool → T.Chunks
  /-- The bit string of an unknown term, along which its open vertices are renamed. -/
  word : ∀ d : Debt T, Word (T.m d.1.use.pass)
  /-- The index of an unknown in the names of the noise products. -/
  pay : Payee T → ℕ
  /-- The kind of noise product for a format and a type. -/
  kind : BatchFormat T → T.Ty → ℕ
  /-- The name of a bin at the inputs. -/
  tgt : Tg T → T.Chunks
  /-- Names for the products of the pads in the sharings of pass `i`. -/
  top : ∀ i, Tg T × (T.stair i).TopProd T.Short → T.Chunks
  /-- Names for the shares of pass `i`. -/
  out : ∀ i, Tg T × (T.stair i).Out T.ht T.Short T.NodeSets → T.Chunks
  /-- An arbitrary type, used to define the cut of a bin, which is the same for all types. -/
  ty₀ : T.Ty

variable (T) in
/-- A setting with a naming. This is enough to draw up the list of unknown terms. -/
structure Ledger : Type 1 extends Setting where
  nm : Names toSetting

namespace Ledger

variable (S : Ledger)

/-- The noise product that cancels the products of type `ty` in a batch. -/
def plane (u : Use S.toSetting) (ty : S.Ty) : Plane S.p := ⟨u.chain, u.level, u.pass, u.slot, S.nm.kind u.kind ty, u.id⟩

/-- The name of a bin in the noise product of its batch and the type `ty`. -/
def name (u : Use S.toSetting) (ty : S.Ty) (y : Tg S.toSetting) : S.ProductName := ⟨S.plane u ty, y.1, S.nm.pay y.2⟩

/-- The cut of a bin in its noise products (Definition 26.19). The tables planted on the two sides use the two
halves. -/
noncomputable def productCut (u : Use S.toSetting) (y : Tg S.toSetting) : Finset S.X :=
  S.σ.coded true (S.L.pl S.me u.chain u.pass) (S.A.enc₂ (S.name u S.nm.ty₀ y))

/-- The cut at which the normal form of a batch opens its roots for a bin. At the inputs a sharing follows, and the cut
comes from a separate code. -/
noncomputable def normCut (u : Use S.toSetting) (y : Tg S.toSetting) : Finset S.X :=
  if u.chain = .inp then S.σ.coded true (S.shCode u.pass) (S.nm.tgt y) else S.productCut u y

/-- The sets of the renaming for open vertex number `j` of a batch, where that vertex has the class `c` and `D` gives
the windows of the vertices to be renamed. -/
noncomputable def renamingSets (u : Use S.toSetting) (j : ℕ) (c : S.Cl) (D : Node S.toSetting → Finset S.X) :
    S.law.Renaming (Node S.toSetting) (S.m u.pass) where
  D := D
  src := fun | none => S.src c | some p => S.src (.ren u.chain u.pass j p, [])
  code := fun | none => S.code c | some p => S.renCode u.chain u.pass j p
  name ν x := if x.1 = [] then S.nm.node ν else S.nm.step ν x.1

/-- The prescribed cut of a root, if it has one (the table in Definition 26.19). -/
noncomputable def rootCut : Root S.toSetting → Option (Finset S.X)
  | .ren u j r β st .. => some ((S.renamingSets u j (Node.cl (r, β)) fun _ => ∅).cut (r, β) st.child)
  | .nrm d _ _ Y _ => some (S.normCut d.use (Y, d.pay))
  | .cp u _ y .. => some (S.productCut u y)
  | _ => none

/-- The forest on all roots, valid or not, with the windows `W` at the roots. -/
noncomputable def rawForest (W : Root S.toSetting → Finset S.X) : Forest S.law (Root S.toSetting) (RC S.R) :=
  ⟨Root.cls, W, S.rootCut, S.nm.node, S.src, S.code⟩

/-- What the steps of its path add to the window of a vertex. -/
noncomputable def ta (ν : Node S.toSetting) : Finset S.X := ((S.rawForest fun _ => ∅).tree ν.1).ta ν.2

/-- The left literals for a pass and a type (Definition 26.19): those that may occur in the terms of the left factors of
a normal form at the inputs. -/
def IsLeftLiteral (i : ℕ) (ty : S.Ty) (l : Lit S.Nd S.C) : Prop :=
  l = S.law.cell (S.src (.nrm .inp i, [])) ty ∨
    S.L.litColor l = some (S.me, .inp, max i 1) ∧ ¬S.SharesSource (.cls (.nrm .inp i, [])) l ∧
      ¬S.SharesSource (.sh i) l ∧ ¬S.SharesSource (.stair i) l ∧ (i = 0 → ¬S.Late .inp l)

/-- The windows of the left factor of a bin, as it goes into the sharing. A term not made of left literals gets all
coordinates. -/
noncomputable def shLeft (u : Use S.toSetting) (ty : S.Ty) (y : Tg S.toSetting) (K : S.Short) : Finset S.X :=
  if Fresh (S.IsLeftLiteral u.pass ty) S.p.nC K.1 then S.A.cset y.1 ∪ S.σ.meet K.1 ∩ (S.normCut u y)ᶜ else univ

/-- The windows of the right factor of a bin, as it goes into the sharing. -/
noncomputable def shRight (u : Use S.toSetting) (ty : S.Ty) (y : Tg S.toSetting) (n : S.NodeSets) : Finset S.X :=
  S.A.cset y.1 ∪ S.σ.meet (S.law.coreTerm (S.src (.nrm u.chain u.pass, [])) ty n) ∩ S.normCut u y

/-- The symbolic sharing of a batch and a type. Its origins stand for bins, through `ι`. -/
noncomputable def sharing (u : Use S.toSetting) (ty : S.Ty) {O : Type} (ι : O → Tg S.toSetting) :=
  (S.stair u.pass).share (fun r => ((.shr u.pass r, []) : S.Cl)) S.ht (fun o => S.shLeft u ty (ι o))
    (fun o => S.shRight u ty (ι o)) (fun x => S.nm.top u.pass (ι x.1, x.2)) fun x => S.nm.out u.pass (ι x.1, x.2)

/-- The set B of a header. Together with the carrier, it lies in the windows of all vertices in the datum. -/
noncomputable def beSet (d : Head S.toSetting) : Finset S.X := d.ka.set S.σ ∩ S.σ.meet d.be

/-- The set Γ of a header, a further set to which the coefficients of the datum are blind. -/
noncomputable def muSet (d : Head S.toSetting) : Finset S.X := d.ka.set S.σ ∩ S.σ.meet d.mu

/-- What open vertex number `j` contributes to the window of a root of the normal form: the set L_j of Definition
26.19. -/
noncomputable def normRootWinAt (d : Debt S.toSetting) (τ : List (Option S.Ty))
    (h : List (S.LitSet × RComp S.toSetting)) (j : ℕ) : Finset S.X :=
  match d.2[j]?, τ[j]?, h[j]? with
  | some _, some none, some h => S.σ.meet h.1
  | some ν, some (some ty), some h => (S.renamingSets d.1.use j ν.cl fun _ => ∅).left ν (S.nm.word d) ty h.2
  | _, _, _ => univ

/-- The window of a root (the table in Definition 26.19). -/
noncomputable def rootWin : Root S.toSetting → Finset S.X
  | .cell _ _ o => S.A.indexWindow o
  | .real _ o => S.A.indexWindow o
  | .copy _ _ o => S.A.indexWindow o
  | .shift o => S.A.indexWindow o
  | .lane v .. => S.B.helperWindow v false
  | .rek y a K _ => S.A.untaggedWindow ⟨y, a, K, .empty⟩
  | .ren u j r β st ty h =>
    rootWin r ∪ S.ta (r, β) ∪ (S.renamingSets u j (Node.cl (r, β)) fun _ => ∅).left (r, β) st.parent ty h
  | .nrm d N τ Y h => S.A.cset Y ∪ S.beSet d ∩ (range N.length).inf (S.normRootWinAt (d, N) τ h)
  | .shr u ty y i => ((S.sharing u ty id).sym y).win i
  | .cp u ty y j c => (S.sharing u ty id).fstF y j c

/-- The window of a vertex: that of its root, together with what its path adds. -/
noncomputable def win (ν : Node S.toSetting) : Finset S.X := S.rootWin ν.1 ∪ S.ta ν

/-- The window of a leaf. Its tables, ciphertexts and evaluation points are all blind to it. -/
noncomputable def leafWin : Leaf S.toSetting → Finset S.X
  | .tree i β => S.win (i.root 0, β)
  | .fin _ _ x => x.set S.σ
  | .lane c v lam a => S.B.helperWindow (Lane.helperIndexOf S.B (Lane.inputHelperName c (S.inp v)) lam) a

/-- The window of a wire. Its value and the tables on its edges are blind to it. -/
noncomputable def wireWin : Wire S.toSetting → Finset S.X
  | .node i β => S.win (i.root 0, β)
  | .leaf l => S.leafWin l
  | .slot l _ e _ => if e = 0 then univ else S.leafWin l

/-- The tag of an item (Definition 26.20), a short description of a set inside the window of its roots. -/
noncomputable def itemTag (i : Item S.toSetting) : S.GridOf :=
  (match i.y.x with | .state _ => Grid.empty | .win x => x).push .inp
    (S.w.zeta S.me i.y.plane (S.A.enc₂ i.y) i.a i.K) 0

/-- A short term whose set lies in the window that the step `c` adds below the vertex `ν`. -/
noncomputable def stepTerm (ν : Node S.toSetting) (c : Role S.Ty × S.Cmp) : S.LitSet :=
  S.law.term (S.src ν.cl) (S.nm.node ν) ((S.rawForest fun _ => ∅).cut ν) c

/-- The grid that lists the terms `stepTerm` along a path in the tree of an item. It is the tag of the gates that
decrypt the end of the path. -/
noncomputable def pathList (i : Item S.toSetting) (β : S.Path) : S.GridOf where
  len f := if f = .item then S.R + 1 else 0
  term f q := if f = .item ∧ 2 ≤ q.1 then (β[q.1 - 2]?).elim ∅ (S.stepTerm (i.root 0, β.take (q.1 - 2))) else ∅
  dep := 0

/-- The tag of a wire (Definition 26.20), a short description of a set inside its window. -/
noncomputable def wireTag : Wire S.toSetting → S.GridOf
  | .node i _ => S.itemTag i
  | .leaf (.tree i _) => S.itemTag i
  | .slot (.tree i β) _ (_ + 1) _ => S.pathList i β
  | _ => .empty

/-- The tag of the wire on one side of an unknown. It is empty for a junta and for the constant 1. -/
noncomputable def unknownTag : Payee S.toSetting → Bool → S.GridOf
  | .pair g, a => (g a).elim .empty S.wireTag
  | .sel _, _ => .empty

/-- The window of an unknown. A junta is a single bit, so it is blind to everything. -/
noncomputable def unknownWin : Payee S.toSetting → Finset S.X
  | .pair g => (g false).elim univ S.wireWin ∩ (g true).elim univ S.wireWin
  | .sel _ => univ

end Ledger

end Pke.IndependentFactors.Shift
