import ThreeXors.IndependentFactors.CopyAndOpen.MergingPads
import ThreeXors.ThinTables.Windows.NamedDisjointSets

/-! # The windows of copies and openings

Three constructions are given here by their windows and spaces. Their tables come in later files.

* The copy of a plan (`Plan.copy`, Definition 21.9) posts both factors under merged pads, and multiplies the factors of
  these pads.
* A copy of a copy is a copy (`Copy.comp`, Lemma 21.11).
* The opening along strings (`Renaming.opening`, Definition 21.12) copies one product down a binary tree, which gives a
  different product for each bit string. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X Ta Nm : Type} [DecidableEq X]

/-- The primary sets T⁰ and T¹ of the name `ta`, which are the two sides of the new cut (Definition 21.8). -/
def Target.side (τ : Target X Ta Nm) (ta : Ta) : Fin 2 → Finset X := ![τ.minus ta, τ.plus ta]

/-- The sets M⁰ and M¹ of Definition 21.8. They extend the primary sets by the two sides of the origin name `n`, which
keeps the cross terms thin when copies with one primary name are merged. -/
def Target.marked (τ : Target X Ta Nm) (ta : Ta) (n : Nm) : Fin 2 → Finset X :=
  ![τ.minus ta ∪ τ.E 0 \ τ.g 0 n, τ.plus ta ∪ τ.g 0 n]

/-- Each of the sets M⁰ and M¹ contains its primary set. -/
theorem Target.side_subset_marked (τ : Target X Ta Nm) (ta : Ta) (n : Nm) (a : Fin 2) :
    τ.side ta a ⊆ τ.marked ta n a := by
  fin_cases a <;> exact Finset.subset_union_left

/-- The window of a product of two factors of pads. It is `D` together with the side `S a` of a cut, within the sets of
both nodes. -/
def pairWin (T : PadTree X) (D : Finset X) (S : Fin 2 → Finset X) (c : T.Node × T.Node) (a : Fin 2) : Finset X :=
  D ∪ T.lam c.1 ∩ T.lam c.2 ∩ S a

theorem pairWin_mono {T : PadTree X} {D D' : Finset X} {S S' : Fin 2 → Finset X} (hD : D ⊆ D') (hS : ∀ a, S a ⊆ S' a)
    (c a) : pairWin T D S c a ⊆ pairWin T D' S' c a :=
  Finset.union_subset_union hD (Finset.inter_subset_inter_left (hS a))

/-- The family of products in which every factor has one component for each element of `Comp`, with the windows `w`. -/
@[reducible] def Pairs.ofComps (O Comp : Type) [Fintype O] [DecidableEq O] [Fintype Comp]
    (w : O → Comp → Fin 2 → Finset X) : Pairs X where
  O := O
  A := O × Comp
  B := O × Comp
  orgA := Prod.fst
  orgB := Prod.fst
  α i := w i.1 i.2 0
  β j := w j.1 j.2 1

/-- **Definition 21.9,** a plan for a copy. Each origin has a class, a set `D` that its new factors will still be blind
to, and a target with a primary name `ta`, which give the new cut. The other names keep cross terms thin. -/
structure Plan (P : Pairs X) (T : PadTree X) (Cl Ta Nm : Type) : Type where
  cls : P.O → Cl
  D : P.O → Finset X
  D_left : ∀ i, D (P.orgA i) ⊆ P.α i
  D_right : ∀ j, D (P.orgB j) ⊆ P.β j
  target : P.O → Target X Ta Nm
  ta : P.O → Ta
  /-- The origin name, which separates copies that will be merged. -/
  org : P.O → Nm
  /-- The names of the products in the pad of a left component. -/
  nameA : P.A → T.Node → Nm
  /-- The names of the products in the pad of a right component. -/
  nameB : P.B → T.Node → Nm

namespace Plan
variable {P : Pairs X} {T : PadTree X} {Cl : Type} (π : Plan P T Cl Ta Nm)

/-- The common cut M¹ of the pads is disjoint from the sets E₁ and E₂, which hold their own cuts. -/
theorem disjoint_marked (o : P.O) (a : Fin 2) :
    Disjoint ((π.target o).marked (π.ta o) (π.org o) 1) ((π.target o).E a.succ) :=
  Finset.disjoint_union_left.2 ⟨(π.target o).disjoint_plus_E ..,
    ((π.target o).disjoint_E (Fin.succ_ne_zero a).symm).mono_left ((π.target o).g_subset ..)⟩

/-- The merged pads under which the left components of an origin are posted. Their own cuts lie in E₁. -/
def left (o : P.O) : Merge T {i // P.orgA i = o} where
  D := π.D o
  α i := P.α i
  H := (π.target o).marked (π.ta o) (π.org o) 1
  E := (π.target o).E 1
  G i y := (π.target o).g 1 (π.nameA i y)
  D_subset i := by simpa only [i.2] using π.D_left i
  G_subset _ _ := (π.target o).g_subset ..
  disjoint := π.disjoint_marked o 0

/-- The merged pads under which the right components of an origin are posted. Their own cuts lie in E₂. -/
def right (o : P.O) : Merge T {j // P.orgB j = o} where
  D := π.D o
  α j := P.β j
  H := (π.target o).marked (π.ta o) (π.org o) 1
  E := (π.target o).E 2
  G j y := (π.target o).g 2 (π.nameB j y)
  D_subset j := by simpa only [j.2] using π.D_right j
  G_subset _ _ := (π.target o).g_subset ..
  disjoint := π.disjoint_marked o 1

/-- A space that contains the merged left factor of the left pads. It records that this factor is blind to E₂, within
the set of a node. -/
def first (o : P.O) : Keys.Sub X := ⨆ y, Bl (π.D o ∪ T.lam y ∩ (π.target o).E 2)

variable [Fintype Cl]

/-- The board of the copy has one post for each component, and a left and a right aggregate for each class. -/
@[reducible] noncomputable def board : Board X P.O where
  L := Cl ⊕ Cl
  Post o := {i // P.orgA i = o} ⊕ {j // P.orgB j = o}
  letter o := Sum.map (fun _ => π.cls o) fun _ => π.cls o
  win _ := Sum.elim (fun i => P.α i) fun j => P.β j

/-- **Definition 21.9,** the copy of a plan. Its remainder comes from the foreign parts of the two aggregates and from
the remainders of the two merged pads. -/
@[reducible] noncomputable def copy : Copy P where
  toBoard := π.board
  Comp := T.Node × T.Node
  src _ i := some (i.map Subtype.val Subtype.val)
  src_org := by rintro o (i | j) _ ⟨⟩; exacts [i.2, j.2]
  src_win := by rintro o (i | j) _ ⟨⟩ <;> rfl
  out o := pairWin T (π.D o) ((π.target o).marked (π.ta o) (π.org o))
  rest o := (π.board.foreignSpace o (.inl (π.cls o)) ⊔ (π.left o).free) * P.rightSpace o ⊔
    (π.board.foreignSpace o (.inr (π.cls o)) ⊔ π.first o * (π.right o).free) * P.leftSpace o
  cof o := Sum.elim (fun c => if c = π.cls o then P.rightSpace o else ⊥)
    fun c => if c = π.cls o then P.leftSpace o else ⊥

end Plan

section Comp
variable {P : Pairs X} (σ : Copy P) {w : P.O → σ.Comp → Fin 2 → Finset X}

/-- A copy `σ` followed by a copy `σ'` of its new products, as in Lemma 21.11. Only the posts of the first copy carry
the old data. -/
@[reducible] noncomputable def Copy.comp (σ' : Copy (.ofComps P.O σ.Comp w)) : Copy P where
  L := σ.L ⊕ σ'.L
  Post o := σ.Post o ⊕ σ'.Post o
  finPost o := @instFintypeSum _ _ (σ.finPost o) (σ'.finPost o)
  letter o := Sum.map (σ.letter o) (σ'.letter o)
  win o := Sum.elim (σ.win o) (σ'.win o)
  Comp := σ'.Comp
  src o := Sum.elim (σ.src o) fun _ => none
  src_org := by rintro o (i | j) x h; exacts [σ.src_org o i x h, nomatch h]
  src_win := by rintro o (i | j) x h; exacts [σ.src_win o i x h, nomatch h]
  out := σ'.out
  rest o := σ.rest o ⊔ σ'.rest o
  cof o := Sum.elim (σ.cof o) (σ'.cof o)

end Comp

/-- Bit strings of length at most `m`. They are the vertices of a binary tree, with the newest bit first. -/
abbrev Word (m : ℕ) : Type := {w : List Bool // w.length ≤ m}

/-- Whether a string has odd length. -/
def Word.odd {m : ℕ} (x : Word m) : Bool := x.1.foldr (fun _ b => !b) false

/-- An edge of the binary tree is a string of length less than `m` and one more bit. -/
abbrev Step (m : ℕ) : Type := {w : List Bool // w.length < m} × Bool

noncomputable instance (m : ℕ) : Fintype {w : List Bool // w.length < m} := (List.finite_length_lt Bool m).fintype

namespace Step
variable {m : ℕ} (st : Step m)

/-- The string at which an edge starts. -/
def parent : Word m := ⟨st.1.1, st.1.2.le⟩

/-- The string at which an edge ends. -/
def child : Word m := ⟨st.2 :: st.1.1, st.1.2⟩

end Step

section Rename
variable {Cell Name Comp : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Comp] {m : ℕ}

/-- The products to be copied along the tree. For each box and each edge, this is the product at the start of the
edge. -/
@[reducible] noncomputable def rounds (w : Cell → Word m → Comp → Fin 2 → Finset X) : Pairs X :=
  .ofComps (Cell × Step m) Comp fun o => w o.1 o.2.parent

/-- The opening made from a copy along all edges of the tree. The name `x` gets the product at the string `nm x`, and
`free` is the space of the remainder at the empty string. -/
@[reducible] noncomputable def Copy.rename {w : Cell → Word m → Comp → Fin 2 → Finset X} (σ : Copy (rounds w))
    (D : Cell → Finset X) (free : Cell → Keys.Sub X) (nm : Name → Word m) : Open X Cell Name where
  L := σ.L
  Post κ := Σ st : Step m, σ.Post (κ, st)
  finPost κ := @Sigma.instFintype _ _ (fun st => σ.finPost (κ, st)) _
  letter κ i := σ.letter (κ, i.1) i.2
  win κ i := σ.win (κ, i.1) i.2
  Comp := Comp
  D := D
  pair κ x := w κ (nm x)
  rest κ _ := free κ ⊔ ⨆ st : Step m, σ.rest (κ, st)
  cof κ _ l := ⨆ st : Step m, σ.cof (κ, st) l

/-- The data of **Definition 21.12,** the opening along strings. The product of a box at a string is cut by a primary
name of its own, in one of two targets that alternate with the length of the string. -/
structure Renaming (T : PadTree X) (Cell : Type) (m : ℕ) (Kd Ta Nm : Type) : Type where
  /-- The window of the value of a box. -/
  D : Cell → Finset X
  /-- Boxes of different kinds use different aggregates. -/
  kind : Cell → Kd
  /-- The targets for the strings of even length (`false`) and of odd length (`true`). -/
  code : Bool → Target X Ta Nm
  /-- The primary name of the product of a box at a string. -/
  home : Cell → Word m → Ta
  /-- The names of the products in the pad of a component. -/
  name : T.Node × T.Node → T.Node → Nm
  /-- All the copies have the same origin name, since they are never merged. -/
  org : Nm

namespace Renaming
variable {T : PadTree X} {Kd : Type} (ρ : Renaming T Cell m Kd Ta Nm)

/-- The windows of the product of a box at a string. -/
def win (κ : Cell) (x : Word m) : T.Node × T.Node → Fin 2 → Finset X :=
  pairWin T (ρ.D κ) ((ρ.code x.odd).side (ρ.home κ x))

/-- The value of a box is a single pad, which is merged at the cut of the empty string. -/
def root (κ : Cell) : Merge T Unit where
  D := ρ.D κ
  α _ := ρ.D κ
  H := (ρ.code false).plus (ρ.home κ ⟨[], m.zero_le⟩)
  E := (ρ.code false).E 1
  G _ y := (ρ.code false).g 1 (ρ.name (y, y) y)
  D_subset _ := subset_rfl
  G_subset _ _ := (ρ.code false).g_subset ..
  disjoint := (ρ.code false).disjoint_plus_E ..

/-- The plan that copies each product to the two longer strings. The two copies go into different classes, since
otherwise a cross term would multiply the left factor of a product by its own right factor. -/
def plan : Plan (rounds ρ.win) T (Kd × Bool) Ta Nm where
  cls o := (ρ.kind o.1, o.2.2)
  D o := ρ.D o.1
  D_left _ := Finset.subset_union_left
  D_right _ := Finset.subset_union_left
  target o := ρ.code o.2.child.odd
  ta o := ρ.home o.1 o.2.child
  org _ := ρ.org
  nameA i := ρ.name i.2
  nameB j := ρ.name j.2

/-- **Definition 21.12,** the opening along strings. The name `x` gets the product at the string `nm x`. -/
@[reducible] noncomputable def opening [Fintype Kd] (nm : Name → Word m) : Open X Cell Name :=
  ρ.plan.copy.rename ρ.D (fun κ => (ρ.root κ).free) nm

end Renaming

end Rename

end Pke.IndependentFactors
