import ThreeXors.IndependentFactors.RunningTime.DataOfSharing
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.MasksAlongLevels
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import Foundations.PolyTime.Calculus.Tactic

/-! # Computing split masks and symbolic sharings

The symbols, shares and pieces of a split mask (Construction 23.29) can be listed, and their windows computed, in
polynomial time (`UStair.draw`). The proof is by induction on the height. The exponent grows at each step, so it matters
that the height is a constant. The same then holds at each origin of a symbolic sharing (Construction 23.33,
`UStair.share`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Unif

noncomputable instance : Coded DrawRole := .ofFinite _

noncomputable instance {X Name Col Mask : Type} {T : PadTree X} [Coded X] [T.IsCoded] [Coded Name] [Coded Col]
    [Coded Mask] [Finite Name] [Finite Col] [Finite Mask] : Coded (Twin T Name Col Mask) :=
  .comap (fun a => (a.G, a.S, a.E, a.cof)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all

namespace Stair
variable {Nd X : Type} {C : Codes} [Fintype Nd] [Coded Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X}
  (F : Stair σ) [F.toFall.IsCoded]

instance instCodedSy : ∀ b, Coded (F.MaskSymbol b)
  | 0 => inferInstanceAs (Coded Unit)
  | b + 1 => have := instCodedSy b; inferInstanceAs (Coded (_ ⊕ _))

instance instCodedPr : ∀ b, Coded (F.Pr b)
  | 0 => inferInstanceAs (Coded Empty)
  | b + 1 => have := instCodedPr b; inferInstanceAs (Coded (_ ⊕ _))

instance instCodedCp : ∀ b, Coded (F.Cp b)
  | 0 => inferInstanceAs (Coded Unit)
  | b + 1 => have := instCodedCp b; inferInstanceAs (Coded (_ ⊕ _))

variable (n : ℕ) (I I' : Type) [Coded I] [Coded I']

instance : Coded (F.TopProd I) := inferInstanceAs (Coded (_ × _))
instance : Coded (F.Task I I') := inferInstanceAs (Coded (_ × _))
instance : Coded (F.OriginSymbol n I I') := inferInstanceAs (Coded (_ ⊕ _))
instance : Coded (F.Out n I I') := inferInstanceAs (Coded (_ × _))
instance : Coded (F.Post n I I') := inferInstanceAs (Coded (_ × _))

end Stair

namespace Time

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Cl Sy J Cp : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Sy a)] [∀ a, Coded (J a)] [∀ a, Coded (Cp a)]
  [∀ a, Finite (Sy a)] [∀ a, Finite (J a)] [∀ a, Finite (Cp a)]

/-- The windows of a split mask (Definition 23.23) are computable in polynomial time: those of its symbols, of its
pieces, and of both factors of its shares. The windows G of the coefficients are not needed. -/
structure UDraw (e : α → Unif.Tree) (D : ∀ a, Draw (X a) (Cl a) (Sy a) (J a) (Cp a)) : Prop where
  win : PTime e fun a => (D a).sym.win
  /-- The windows of the pieces of the mask. -/
  maskF : PTime e fun a => (D a).maskF
  /-- The windows of the pieces of the first factor of each share. -/
  fstF : PTime e fun a => (D a).fstF
  /-- The window of the second factor of each share. -/
  snd : PTime e fun a => (D a).snd

omit [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] in
theorem UDraw.pull {D : ∀ a, Draw (X a) (Cl a) (Sy a) (J a) (Cp a)} (h : UDraw e D) (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : UDraw e' fun a => D (φ a) :=
  ⟨h.win.pull φ hφ, h.maskF.pull φ hφ, h.fstF.pull φ hφ, h.snd.pull φ hφ⟩

/-- The windows of a symbolic sharing at the origin `o` are computable in polynomial time: those of its symbols, of both
factors of its shares, and of its posts. -/
structure UOrigin (e : α → Unif.Tree) {O I I' Pc : α → Type} {Kd : Type} [∀ a, Coded (Pc a)] [∀ a, Finite (Pc a)]
    (Z : ∀ a, Sharing (X a) (Cl a) (O a) (I a) (I' a) (Sy a) (J a) (Cp a) Kd (Pc a)) (o : ∀ a, O a) : Prop where
  win : PTime e fun a => ((Z a).sym (o a)).win
  fstF : PTime e fun a => (Z a).fstF (o a)
  snd : PTime e fun a => (Z a).snd (o a)
  /-- The windows of the pieces of the posts. -/
  postF : PTime e fun a => (Z a).postF (o a)

section Step
variable {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {Name Col Mask : α → Type} [∀ a, Coded (Name a)]
  [∀ a, Coded (Col a)] [∀ a, Coded (Mask a)] [∀ a, Finite (Name a)] [∀ a, Finite (Col a)] [∀ a, Finite (Mask a)]

omit [∀ a, Finite (J a)] [∀ a, Finite (Name a)] [∀ a, Finite (Col a)] in
/-- The row to which a product belongs. -/
@[ptime] theorem ptime_rowsRow {x : ∀ a, Name a ⊕ Col a × J a} (hx : PTime e x) : PTime e fun a => Rows.row (x a) :=
  hx.sumElim PTime.var.inl PTime.var.fst.inr

section
variable {G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)} {S : ∀ a, Col a → (T a).Node → Finset (X a)}
  {x : ∀ a, Name a ⊕ Col a × (T a).Node} (hX : Unif.Listed e X) (hT : UPadTree e T) (hG : PTime e G) (hS : PTime e S)
  (hx : PTime e x)
include hT hG hS hx

omit [∀ a, Fintype (X a)] in
/-- The window of the second factor of a product. -/
@[ptime] theorem ptime_second : PTime e fun a => (G a).second (T a) (S a) (x a) := by
  unfold Rows.second
  ptime
include hX

/-- The window of the factor of a pad that multiplies the row in a product. -/
@[ptime] theorem ptime_firstWin : PTime e fun a => (G a).firstWin (T a) (S a) (x a) := by
  unfold Rows.firstWin
  ptime
end

variable {t : ∀ a, Twin (T a) (Name a) (Col a) (Mask a)} {r : ∀ a, Option (Bool × (Name a ⊕ Col a))}

section
omit [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- A pair of row schemes is written down as the two schemes, the cuts for their columns, and the windows of the masking
row and the cofactor. -/
theorem ptime_twin_iff : PTime e t ↔ PTime e fun a => ((t a).G, (t a).S, (t a).E, (t a).cof) := .rfl
@[ptime] theorem ptime_twinG (ht : PTime e t) : PTime e fun a => (t a).G := (ptime_twin_iff.1 ht).fst
@[ptime] theorem ptime_twinS (ht : PTime e t) : PTime e fun a => (t a).S := (ptime_twin_iff.1 ht).snd.fst
@[ptime] theorem ptime_rowWin (ht : PTime e t) (hr : PTime e r) : PTime e fun a => (t a).rowWin (r a) := by
  have := (ptime_twin_iff.1 ht).snd.snd.fst
  unfold Twin.rowWin
  ptime
@[ptime] theorem ptime_rowCof (ht : PTime e t) (hr : PTime e r) : PTime e fun a => (t a).rowCof (r a) := by
  have := (ptime_twin_iff.1 ht).snd.snd.snd
  unfold Twin.rowCof
  ptime

variable {D : ∀ a, DrawChild (Name a) (Col a) (Mask a) → Draw (X a) (Cl a) (Sy a) (J a) (Cp a)}

/-- The windows of the pieces of a row, given those of the submasks `D`. -/
theorem ptime_rowPieceWin {c : ∀ a, RowPiece (Name a) (Col a) (Mask a) (Cp a)} (ht : PTime e t)
    (hD : UDraw (ext e fun a => DrawChild (Name a) (Col a) (Mask a)) fun p => D p.1 p.2) (hr : PTime e r)
    (hc : PTime e c) : PTime e fun a => (t a).pieceWin (D a) (r a) (c a) :=
  have := hD.maskF
  PTime.congr (f := fun a => (c a).elim (fun _ => (t a).rowWin (r a)) fun x =>
    x.1.elim ((t a).rowWin (r a)) fun m => (D a (r a, m)).maskF x.2) (by ptime) fun a => by
      rcases c a with _ | ⟨_ | _, _⟩ <;> rfl

end

variable {D : ∀ a, DrawChild (Name a) (Col a) (Mask a) → Draw (X a) (Cl a) (Sy a) (J a) (Cp a)}

/-- The inductive step: a split mask is computable if its two row schemes and all its submasks are. -/
theorem UDraw.step [∀ a, Inhabited (Cp a)] (hX : Unif.Listed e X) (hT : UPadTree e T) (ht : PTime e t)
    (hD : UDraw (ext e fun a => DrawChild (Name a) (Col a) (Mask a)) fun p => D p.1 p.2) (hSy : Unif.Listed e Sy)
    (hJ : Unif.Listed e J) (hCp : Unif.Listed e Cp) (hd : PTime e fun a => (default : Cp a))
    (κ : ∀ a, DrawRole → Cl a) (A : ∀ a, Set (Cl a)) : UDraw e fun a => .step (t a) (κ a) (A a) (D a) := by
  have rows := (ptime_twinG ht).app _ _ (.const true)
  have := (ptime_rowsOwn rows).listed.of_sum_left
  have := (ptime_rowsOwn rows).listed.of_sum_right
  have := (ptime_rowsMask rows).listed
  have rowF : PTime (ext (ext e fun a => Option (Bool × (Name a ⊕ Col a))) fun p =>
      RowPiece (Name p.1) (Col p.1) (Mask p.1) (Cp p.1)) fun p => (t p.1.1).pieceWin (D p.1.1) p.1.2 p.2 :=
    ptime_rowPieceWin (by ptime) hD⟪fun p => ⟨p.1.1.1, p.2⟩⟫ (by ptime) .var
  obtain ⟨_, _, _, _⟩ := hD
  refine ⟨?_, .lam (by ptime) ?_, ?_, ?_⟩ <;> unfold Draw.step
  · unfold Twin.own
    ptime
  · ptime
  · ptime
  · ptime

variable {O I I' : α → Type} [∀ a, Coded (I a)] [∀ a, Coded (I' a)] [∀ a, Finite (I a)] [∀ a, Finite (I' a)]
  {t : ∀ a, Top (T a) (O a) (I a) (I' a) (Name a) (Col a) (Mask a)} {o : ∀ a, O a}

/-- A symbolic sharing is computable at an origin if the row schemes and the split masks of the tasks at that origin
are. -/
theorem UOrigin.share {D : ∀ a, O a → TopTask (I a) (I' a) (Name a) (Col a) (T a).Node →
      Draw (X a) (Cl a) (Sy a) (J a) (Cp a)} (hT : UPadTree e T) (hG : PTime e fun a => (t a).G (o a))
    (hD : UDraw (ext e fun a => TopTask (I a) (I' a) (Name a) (Col a) (T a).Node) fun p => D p.1 (o p.1) p.2)
    (own : Unif.Listed e fun a => TopSymbol (I a) (Name a) (Col a) (Mask a) (T a).Leaf)
    (tasks : Unif.Listed e fun a => TopTask (I a) (I' a) (Name a) (Col a) (T a).Node) (hSy : Unif.Listed e Sy)
    (hJ : Unif.Listed e J) (hCp : Unif.Listed e Cp) (κ : ∀ a, DrawRole → Cl a) (A : ∀ a, Set (Cl a)) {Kd : Type}
    (kind : ∀ a, Name a ⊕ Col a × (T a).Node → Kd) :
    UOrigin e (fun a => (t a).share (D a) (κ a) (A a) (kind a)) o := by
  obtain ⟨_, _, _, _⟩ := hD
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Top.share
  · unfold Top.own
    ptime
  all_goals ptime

end Step

variable {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)]
  {σ : ∀ a, System (Nd a) (C a) (X a)} {F : ∀ a, Stair (σ a)} [∀ a, (F a).toFall.IsCoded] {b n : α → ℕ}

/-- Staircase data (Definition 23.24) are computable in polynomial time: the descent data, the partition and the part of
each level. It is also decidable whether a part belongs to some level. -/
structure UStair (e : α → Unif.Tree) (F : ∀ a, Stair (σ a)) [∀ a, (F a).toFall.IsCoded] : Prop where
  fall : UFall e fun a => (F a).toFall
  part : PTime e fun a => (F a).part
  cells : PTime (ext e fun _ => ℕ) fun p => (F p.1).cell p.2
  isCell : PDec (ext e fun a => (C a).Cell) fun p => ∃ k, p.2 = (F p.1).cell k

omit [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (X a)] in
/-- The kind of a product: input, gate or column. -/
@[ptime] theorem ptime_stairKind {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {V Jx Y : α → Type} [∀ a, Coded (V a)]
    [∀ a, Coded (Jx a)] [∀ a, Coded (Y a)] {x : ∀ a, RowName (T a) (V a) (Jx a) ⊕ Y a} (hx : PTime e x) :
    PTime e fun a => Stair.kind (x a) := by
  unfold Stair.kind
  ptime

namespace UStair
variable (h : UStair e F)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UStair e' fun a => F (φ a) :=
  ⟨h.fall.pull φ hφ, h.part.pull φ hφ, h.cells.pull _ (hφ.ext_map _), h.isCell.pull _ (hφ.ext_map _)⟩

attribute [ptime] fall

/-- The literal for the part of level `b`. -/
@[ptime] theorem step (hb : PTime e b) : PTime e fun a => (F a).step (b a) :=
  .litPart (.const _) h.part (h.cells.subst (f := fun a => (F a).cell) hb)

/-- The staircase. -/
@[ptime] theorem ptime_staircase : PTime e fun a => (F a).staircase := by
  have := h.fall.sys.real
  unfold Stair.staircase
  ptime

/-- The pool of the staircase data is decidable. -/
@[ptime] theorem own {l : ∀ a, Lit (Nd a) (C a)} (hn : PTime e n) (hl : PTime e l) :
    PDec e fun a => (F a).Own (n a) (l a) := by
  have := h.part
  have := h.isCell
  have := h.fall.sys.codes.cell
  refine (h.fall.ownBelow hn.succ hl).or (PDec.congr (p := fun a => ∃ c, (∃ k, c = (F a).cell k) ∧
    l a = .part true (F a).part c) (by ptime) fun _ => by
      simp only [Stair.step]
      first
        | exact ⟨fun ⟨k, hk⟩ => ⟨_, ⟨k, rfl⟩, hk⟩, fun ⟨_, ⟨k, e⟩, hk⟩ => ⟨k, e ▸ hk⟩⟩
        | exact ⟨fun ⟨_, ⟨k, e⟩, hk⟩ => ⟨k, e ▸ hk⟩, fun ⟨k, hk⟩ => ⟨_, ⟨k, rfl⟩, hk⟩⟩)

section Law
variable {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {w be : ∀ a, Finset (X a)} (hb : PTime e b) (hw : PTime e w)
  (hbe : PTime e be)
include hb

/-- The row scheme of level `b` on a tree, given the names `nm` of its products. -/
theorem law {nm : ∀ a, RowName (T a) (F a).V (F a).Jx ⊕ RowCol (T a) (F a).V (F a).Jx × (F a).full.Node →
      (C a).Area → (C a).Chunk} (hT : UPadTree e T) (hw : PTime e w) (hbe : PTime e be) (hnm : PTime e nm) :
    PTime e fun a => (F a).law (b a) (T a) (w a) (be a) (nm a) := by
  have := h.fall.sys
  have := this.points
  unfold Stair.law
  ptime [USystem.coded]
omit hb in
@[ptime] theorem maskNodes {m : ∀ a, (F a).Mask (b a)} (hm : PTime e m) :
    PTime e fun a => (F a).maskNodes (b a) (m a) := by
  have := h.fall.sys.la
  have := h.fall.sys.points
  unfold Fall.maskNodes
  ptime
include hw hbe

/-- The coordinates that carry the cuts of each of the two row schemes of a level. -/
@[ptime] theorem room {s : α → Bool} (hs : PTime e s) : PTime e fun a => (F a).room (b a) (w a) (be a) (s a) := by
  have := h.fall.sys
  have := this.points
  have := h.fall.tag
  have := h.fall.area.listed
  unfold Stair.room Stair.split
  ptime [USystem.coded]

/-- The two row schemes of a level, for the mask window `w` and the cofactor window `be`. -/
theorem twin {nm : ∀ a, (F a).Prod (b a) → (C a).Area → (C a).Chunk} (hnm : PTime e nm) :
    PTime e fun a => (F a).twin (b a) (w a) (be a) (nm a) := by
  have := h.fall.sys
  unfold Stair.twin
  refine ptime_twin_iff.2 ?_
  ptime [USystem.coded, law]
end Law

/-! ## Split masks of constant height -/

/-- The symbols of a split mask of constant height can be listed. -/
theorem listed_maskSymbols (k : ℕ) : Unif.Listed e fun a => (F a).MaskSymbol k := by
  induction k with
  | zero => exact .const Unit
  | succ k ih =>
    exact show Unif.Listed e fun a =>
      DrawOwn ((F a).Row k) ((F a).Col k) (F a).full.Leaf ⊕ (F a).Child k × (F a).MaskSymbol k by ptime

/-- The shares of a split mask of constant height can be listed. -/
theorem pr (k : ℕ) : Unif.Listed e fun a => (F a).Pr k := by
  induction k with
  | zero => exact .const Empty
  | succ k ih => exact show Unif.Listed e fun a => (F a).Prod k ⊕ (F a).Child k × (F a).Pr k by ptime

/-- The pieces of a split mask of constant height can be listed. -/
theorem cp (k : ℕ) : Unif.Listed e fun a => (F a).Cp k := by
  induction k with
  | zero => exact .const Unit
  | succ k ih =>
    exact show Unif.Listed e fun a => RowPiece ((F a).Row k) ((F a).Col k) ((F a).Mask k) ((F a).Cp k) by ptime

/-- The split mask of Construction 23.29 is computable for every constant height `k`. -/
theorem draw (k : ℕ) (κ : ∀ a, ℕ × DrawRole → Cl a) {w be : ∀ a, Finset (X a)}
    {nm : ∀ a, (F a).Pr k → (C a).Area → (C a).Chunk} (hw : PTime e w) (hbe : PTime e be) (hnm : PTime e nm) :
    UDraw e fun a => (F a).draw (κ a) k (w a) (be a) (nm a) := by
  induction k generalizing α with
  | zero =>
    have unit : PTime e fun a (_ : Unit) => w a := .pi_const fun _ => hw
    exact ⟨unit, unit, .pi_const (I := Empty) nofun, .pi_const (I := Empty) nofun⟩
  | succ k ih =>
    replace hnm : PTime e fun a (j : (F a).Prod k ⊕ (F a).Child k × (F a).Pr k) => nm a j := hnm
    have := h.pr k
    -- Compute the two row schemes of this level. They give the windows of the submasks, to which the induction applies.
    have twin := h.twin (.const k) hw hbe (nm := fun a x => nm a (.inl x)) (by ptime)
    unfold Stair.draw
    refine .step h.fall.sys.points h.fall.full twin ?_ (h.listed_maskSymbols k) (h.pr k) (h.cp k) ?_ _ _
    · refine ih (h.pull _ ptree_ext) _ ?_ ?_ ?_ <;> ptime
    cases k
    exacts [.const (), (PTime.none (β := fun a => (F a).Row _ ⊕ (F a).Col _)).inl]

omit h in
/-- The level and purpose of a symbol, which determine its class. -/
theorem ptime_symbolRole (k : ℕ) {y : ∀ a, (F a).MaskSymbol k} (hy : PTime e y) :
    PTime e fun a => (F a).symbolRole k (y a) := by
  induction k generalizing α with
  | zero => exact .const _
  | succ k ih =>
    refine PTime.sumCases (f := fun a (y : DrawOwn ((F a).Row k) ((F a).Col k) (F a).full.Leaf ⊕
      (F a).Child k × (F a).MaskSymbol k) => (F a).symbolRole (k + 1) y) hy ?_ (ih PTime.var.snd)
    exact PTime.congr (f := fun p => (k + 1, p.2.elim (fun x => x.1.elim DrawRole.left fun _ => .shared) fun x =>
      bif x.1 then .col true else .col false)) (by ptime) fun p => by rcases p.2 with ⟨_ | _, _⟩ | ⟨_ | _, _⟩ <;> rfl

omit h in
/-- The side of a share of a split mask. -/
theorem side (k : ℕ) {y : ∀ a, (F a).Pr k} (hy : PTime e y) : PTime e fun a => (F a).side k (y a) := by
  induction k generalizing α with
  | zero => exact (PTime.const 0).congr fun a => (y a).elim
  | succ k ih =>
    refine PTime.sumCases (f := fun a (y : (F a).Prod k ⊕ (F a).Child k × (F a).Pr k) => (F a).side (k + 1) y) hy
      (show PTime _ fun p : Σ a, (F a).Prod k => if p.2.1 then (0 : F2) else 1 by ptime) ?_
    have := ih (e := ext e fun a => (F a).Child k × (F a).Pr k) PTime.var.snd
    change PTime _ fun p : Σ a, (F a).Child k × (F a).Pr k => _ + if Twin.rowLaw p.2.1.1 then (0 : F2) else 1
    unfold Twin.rowLaw
    ptime

omit h in
/-- The kind of a share of a split mask. -/
theorem ptime_shareKind (k : ℕ) {y : ∀ a, (F a).Pr k} (hy : PTime e y) : PTime e fun a => (F a).shareKind k (y a) := by
  induction k generalizing α with
  | zero => exact (PTime.const 0).congr fun a => (y a).elim
  | succ k ih =>
    exact PTime.sumCases (f := fun a (y : (F a).Prod k ⊕ (F a).Child k × (F a).Pr k) => (F a).shareKind (k + 1) y) hy
      (ptime_stairKind PTime.var.snd) (ih PTime.var.snd)

/-! ## The sharing itself -/

variable {O I I' : α → Type} [∀ a, Coded (I a)] [∀ a, Coded (I' a)]

section
variable (hn : ∃ k, ∀ a, n a = k)
include hn
omit h

/-- The level and purpose of a symbol of the sharing. -/
theorem ptime_originSymbolRole {y : ∀ a, (F a).OriginSymbol (n a) (I a) (I' a)} (hy : PTime e y) :
    PTime e fun a => (F a).originSymbolRole (n a) (y a) := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  unfold Stair.originSymbolRole
  ptime [ptime_symbolRole]

/-- The side of a share of the sharing. -/
theorem outSide {y : ∀ a, (F a).Out (n a) (I a) (I' a)} (hy : PTime e y) :
    PTime e fun a => (F a).outSide (n a) (y a) := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  unfold Stair.outSide
  ptime [side]

/-- The kind of a share of the sharing. -/
theorem outKind {y : ∀ a, (F a).Out (n a) (I a) (I' a)} (hy : PTime e y) :
    PTime e fun a => (F a).outKind (n a) (y a) := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  exact ptime_shareKind k hy.snd
end

variable [∀ a, Finite (I a)] [∀ a, Finite (I' a)] (hn : ∃ k, ∀ a, n a = k) (hI : Unif.Listed e I)
  (hI' : Unif.Listed e I')

include hI in
/-- The products in the pads of the left components can be listed. -/
theorem topProd : Unif.Listed e fun a => (F a).TopProd (I a) := by ptime
include hI hI' in
/-- The tasks of the sharing can be listed. -/
theorem task : Unif.Listed e fun a => (F a).Task (I a) (I' a) := by ptime

include hn

/-- The pieces of a share can be listed. -/
theorem comps : Unif.Listed e fun a => (F a).Cp (n a) := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  exact h.cp k

section
include hI hI'

/-- The symbols of an origin can be listed. -/
theorem idx : Unif.Listed e fun a => (F a).OriginSymbol (n a) (I a) (I' a) := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  have := h.listed_maskSymbols k
  ptime

/-- The shares of an origin can be listed. -/
theorem out : Unif.Listed e fun a => (F a).Out (n a) (I a) (I' a) := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  exact (h.task hI hI').prod (h.pr k)

/-- The pieces of the posts of an origin can be listed. -/
theorem post : Unif.Listed e fun a => (F a).Post (n a) (I a) (I' a) := (h.task hI hI').prod (h.comps hn)
end

/-- The symbolic sharing of Construction 23.33 is computable at an origin `o`, given only the windows and names at that
origin. The set of all origins need not be listed, or even finite. -/
theorem share (κ : ∀ a, ℕ × DrawRole → Cl a) {left : ∀ a, O a → I a → Finset (X a)}
    {right : ∀ a, O a → I' a → Finset (X a)} {nt : ∀ a, O a × (F a).TopProd (I a) → (C a).Area → (C a).Chunk}
    {nm : ∀ a, O a × (F a).Out (n a) (I a) (I' a) → (C a).Area → (C a).Chunk} {o : ∀ a, O a}
    (hleft : PTime e fun a => left a (o a)) (hright : PTime e fun a => right a (o a))
    (hnt : PTime (ext e fun a => (F a).TopProd (I a)) fun p => nt p.1 (o p.1, p.2))
    (hnm : PTime (ext e fun a => (F a).Out (n a) (I a) (I' a)) fun p => nm p.1 (o p.1, p.2)) :
    UOrigin e (fun a => (F a).share (κ a) (n a) (left a) (right a) (nt a) (nm a)) o := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = fun _ => k := funext hk
  have := hleft.listed
  have := hright.listed
  have := h.fall.sys
  have := this.points
  have := h.pr k
  -- The row schemes that hide the left components, and the cuts for their columns.
  have G : PTime e fun a => ((F a).top k (left a) (right a) (nt a)).G (o a) := by
    unfold Stair.top
    ptime [law]
  have S : PTime e fun a => ((F a).top k (left a) (right a) (nt a)).S (o a) := by
    unfold Stair.top
    ptime [USystem.coded]
  unfold Stair.share
  refine .share h.fall.full G ?_ (by ptime) (by ptime) (h.listed_maskSymbols k) (h.pr k) (h.cp k) _ _ _
  -- Each task has a split mask, for which we compute the mask window, the cofactor window and the names.
  refine (h.pull _ ptree_ext).draw k _ ?_ ?_ ?_
  · unfold Top.first
    ptime
  · unfold Top.second
    ptime
  · ptime

end UStair

end Time

end Pke.IndependentFactors
