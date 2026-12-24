import ThreeXors.Compression.NoiseSpaces.FeasibleSets
import ThreeXors.IndependentFactors.Shifts.Windows.SeparatingLiterals

/-! # States and moves

The definitions of Sections 24.6 and 24.7. Every induced term has its carrier cut by a window of a frame, and carriers
must not shrink forever. A state (`Datum.IsState`) is a carrier that is still thick after being cut by a window of each
of its two frames. It consists of a zone term and at most one binding for each side. A move says what is left of a state
after one such cut, and does so in a way that cuts each part only a bounded number of times.

The windows of the helper frames will be defined from carriers. To avoid a circle, states are defined by coarse windows
(`Base.IsWin`), which do not mention carriers. Every true window of a frame contains one of them. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A]

/-- A base datum with the map enc₁, which encodes the feasible zone terms as chunk strings. -/
structure Datum (w : Ground Nd C X A) : Type extends Base w where
  /-- The chunk string of each zone term. -/
  enc₁ : ZTerm A → C.Area → C.Chunk
  enc₁_injOn : Set.InjOn enc₁ {t | w.Feasible t.2}

/-- A binding (h, ω, ρ) (Definition 24.31). It stands for the half X(h, ω) of the helper in the lower zone, cut by the
atoms in ρ. -/
structure Binding (A : Type) : Type where
  /-- The helper. -/
  h : Helper
  /-- The zone term ω that determines the half. In a state it contains the state's own zone term. -/
  om : ZTerm A
  /-- The atoms ρ by which the half is cut. -/
  rest : Finset A

/-- A prestate (Definition 24.31): a zone term and at most one binding for each side. A side without a binding is called
free. -/
structure Triple (A : Type) : Type where
  /-- The zone term. -/
  O : ZTerm A
  /-- The binding of each side, if there is one. -/
  F : Bool → Option (Binding A)

/-- An option (Definition 24.32) describes a window of a frame. It is an output grid of the other sheet (`final`), a
further window of the frame g_* (`extra`), or a zone term, a factor core and a chunk for a helper. -/
inductive Opt (C : Codes) (A : Type) : Type
  | final (φ : A)
  | extra (K : Finset A)
  | helper (h : Helper) (om : ZTerm A) (lam : Finset A) (a : C.Chunk)

/-- A helper tag (Definition 24.34), by which a window of the table q is cut: nothing, an output grid, a coarse window
of a helper, or the window pair t^±(α, k, α') inside a half of the helper for the inputs. -/
inductive HTag (C : Codes) (A : Type) : Type
  | none
  | final (φ : A)
  | coarse (h : Helper) (lam : Finset A) (a : C.Chunk)
  | half (s : Bool) (a : C.Chunk) (lam : Finset A) (a' : C.Chunk)

/-- The form of a helper tag: its constructor and, for a half, its sign. -/
inductive Form : Type
  | none
  | final
  | coarse
  | half (s : Bool)
  deriving DecidableEq

instance : Fintype Form :=
  ⟨{.none, .final, .coarse, .half false, .half true}, by rintro (_ | _ | _ | _ | _) <;> simp⟩

/-- The form of a helper tag. -/
def HTag.form : HTag C A → Form
  | .none => .none
  | .final _ => .final
  | .coarse .. => .coarse
  | .half s .. => .half s

/-- A zone term as a plain prestate, with both sides free. -/
def Triple.plain (t : ZTerm A) : Triple A := ⟨t, fun _ => none⟩

/-- The binding cut by a window pair. A binding lies in the lower zone, so only the lower component matters. -/
def Binding.cut (W : WindowPair A) (F : Binding A) : Binding A := ⟨F.h, F.om, F.rest ∪ W false⟩

namespace Ground

variable (w : Ground Nd C X A) (c : Bool)

/-- The literal r^± of the sort `𝔰`: for `s = true` the part of the sheet's partition that belongs to this sort, and
otherwise its complement. -/
def home (s : Bool) (𝔰 : Srt) : A := w.lit (.part s (w.codes.part c) (w.codes.cell 𝔰))

/-- A literal of the code c⁰ of a helper, which defines its halves in the lower zone. -/
def lowLit (s : Bool) (h : Helper) (j : C.Area) (a : C.Chunk) : A := w.lit (.reg s (w.codes.low c h) j a)

/-- A literal in the first region of the code c¹ of a helper, which defines its halves in the upper zone. -/
noncomputable def highLit (s : Bool) (h : Helper) (a : C.Chunk) : A :=
  w.lit ((w.codes.high c h).halfLit s none (r₀ C) a)

/-- The positive literal prim of the helper's primary part. -/
def primaryLit (h : Helper) : A := w.lit ((w.codes.high c h).cellLit none)

/-- The set S^s(z) of the chunk string `z` in the code c¹ of a helper. -/
noncomputable def highSet (s : Bool) (h : Helper) (z : C.Area → C.Chunk) : Finset X :=
  w.sys.coded s ((w.codes.high c h).region none) z

/-- A factor core for the helper `h` (Definition 24.26) consists of at most its primary literal and two nodes above the
middle depth. -/
def IsLaneCore (h : Helper) (lam : Finset A) : Prop := ∃ K, w.UpperNodes 2 K ∧ lam ⊆ insert (w.primaryLit c h) K

/-- The set ⟨k⟩ of a factor core, which includes the whole lower zone. -/
def coreSet (lam : Finset A) : Finset X := w.sys.low ∪ w.meet lam

/-- The coarse window W(h, k, α) of a helper, for the factor core `lam` and the chunk `a`. -/
noncomputable def coarse (h : Helper) (lam : Finset A) (a : C.Chunk) : WindowPair A
  | false => {w.home c false h.1}
  | true => insert (w.highLit c false h a) lam

/-- The window pair of a helper tag for the helper `h`. -/
noncomputable def tagWin (h : Helper) : HTag C A → WindowPair A
  | .none, _ => ∅
  | .final φ, _ => {φ}
  | .coarse h' lam a, z => w.coarse c h' lam a z
  | .half s a _ _, false => {w.home c true h.1, w.lowLit c s (h.1, false) (r₀ C) a}
  | .half s _ lam a', true => insert (w.highLit c s (h.1, false) a') lam

/-- The helper tags for the helper `h` and the frame `g` (Definition 24.34). A helper for the inputs has only the empty
tag. -/
def IsHTag (h : Helper) (g : Frame) : HTag C A → Prop
  | .none => h.2 = false
  | .final φ => h.2 = true ∧ w.Terminal (!c) φ
  | .coarse h' lam _ => h.2 = true ∧ g = some (c, h') ∧ w.IsLaneCore c h' lam
  | .half _ _ lam _ => h.2 = true ∧ w.IsLaneCore c (h.1, false) lam

/-- The safe literals of a helper (Definition 24.26): the negative literals in the first region of its code c¹, and its
primary literal. Apart from nodes, the upper components of its coarse windows consist of these. -/
def Calm (h : Helper) (l : Lit Nd C) : Prop :=
  (∃ a, l = (w.codes.high c h).halfLit false none (r₀ C) a) ∨ l = (w.codes.high c h).cellLit none

/-- The base literals of a sort (Definition 24.28): nodes, factor literals of this sort, and safe literals of the
helpers of other variants. -/
def BaseLit (𝔰 : Srt) (l : Lit Nd C) : Prop :=
  (∃ ν, l = .node ν) ∨ w.flagOf l = some (c, some 𝔰) ∨ ∃ h : Helper, h.1.1 ≠ 𝔰.1 ∧ w.Calm c h l

/-- The atoms `β`, taken in the upper zone, form a base term of the sort `𝔰` (Definition 24.28). Base terms give the
windows of the space B, from which the table t is drawn. -/
def IsBase (𝔰 : Srt) (β : Finset A) : Prop :=
  ∃ F T, β ⊆ F ∪ T ∧ w.Terminals (!c) 2 F ∧ w.Term (w.BaseLit c 𝔰) w.nB T

/-- The coarse window W_ς of an option. -/
noncomputable def win : Opt C A → WindowPair A
  | .final φ => fun _ => {φ}
  | .extra K => fun _ => K
  | .helper h _ lam a => w.coarse c h lam a

end Ground

variable {w : Ground Nd C X A}

namespace Base

variable (b : Base w)

/-- The coarse windows of the frame `g` (Definition 24.26): the output grids of the other sheet, the further windows
from the base datum if `g` is g_*, and the pairs W(g, k, α) if `g` is a helper. -/
def IsWin (g : Frame) (W : WindowPair A) : Prop :=
  (∃ φ, w.Terminal (!b.me) φ ∧ W = fun _ => {φ}) ∨ (∃ K ∈ b.KK, g = none ∧ W = fun _ => K) ∨
    ∃ h lam a, w.IsLaneCore b.me h lam ∧ g = some (b.me, h) ∧ W = w.coarse b.me h lam a

theorem IsWin.final {b : Base w} (g φ) (h : w.Terminal (!b.me) φ) : b.IsWin g fun _ => {φ} := .inl ⟨φ, h, rfl⟩

theorem IsWin.extra {b : Base w} (K) (h : K ∈ b.KK) : b.IsWin none fun _ => K := .inr (.inl ⟨K, h, rfl, rfl⟩)

theorem IsWin.coarse {b : Base w} (h lam a) (e : w.IsLaneCore b.me h lam) :
    b.IsWin (some (b.me, h)) (w.coarse b.me h lam a) := .inr (.inr ⟨h, lam, a, e, rfl, rfl⟩)

/-- A coarse window of some helper of the side `a`. -/
def SideWin (a : Bool) (W : WindowPair A) : Prop := ∃ h : Helper, h.1.2 = a ∧ b.IsWin (some (b.me, h)) W

/-- The windows by which a side with the frame `g` and the binding `F` may still cut a prestate: all coarse windows of
`g` if the side is free, and only the trivial window if it is bound. -/
def Cuts (g : Frame) (F : Option (Binding A)) (W : WindowPair A) : Prop :=
  F = none ∧ b.IsWin g W ∨ F ≠ none ∧ W = fun _ => ∅

/-- `θ` is empty, or the upper component of a coarse window of a frame in `S`. -/
def UpperWin (S : Frame → Prop) (θ : Finset A) : Prop := θ = ∅ ∨ ∃ g W, S g ∧ b.IsWin g W ∧ θ = W true

/-- The options for the frame `g` (Definition 24.32). -/
def IsOpt (g : Frame) : Opt C A → Prop
  | .final φ => w.Terminal (!b.me) φ
  | .extra K => g = none ∧ K ∈ b.KK
  | .helper h om lam _ => g = some (b.me, h) ∧ w.Feasible om.2 ∧ w.IsLaneCore b.me h lam

end Base

namespace Datum

variable (p : Datum w)

/-- The set X(h, ω): the half that the helper `h` assigns to the zone term `om` in the lower zone. -/
noncomputable def named (h : Helper) (om : ZTerm A) : Finset X :=
  w.sys.low ∩ w.set (w.home p.me true h.1) ∩ w.sys.coded true (w.codes.low p.me h) (p.enc₁ om)

/-- The set of the binding on a side. It is empty if the side is free. -/
noncomputable def bindingSet : Option (Binding A) → Finset X
  | none => ∅
  | some F => p.named F.h F.om ∩ w.meet F.rest

/-- The set of a prestate: the union of the sets of its zone term and its bindings. -/
noncomputable def stateSet (Y : Triple A) : Finset X :=
  w.ztermSet Y.O ∪ p.bindingSet (Y.F false) ∪ p.bindingSet (Y.F true)

/-- The residue of a binding at the region `j` and the chunk `a`. It is what survives a cut by a window of the same
helper for another zone term, whose chunk string has `a` in this region. -/
def residueAtChunk (F : Binding A) (j : C.Area) (a : C.Chunk) : ZTerm A :=
  (false, {w.home p.me true F.h.1, w.lowLit p.me true F.h j (p.enc₁ F.om j), w.lowLit p.me false F.h j a} ∪
    F.rest)

/-- The residue of a binding at the output grid `φ`: a zone term that lies inside both. -/
noncomputable def residueAtGrid (F : Binding A) (φ : A) : ZTerm A :=
  (false, {w.home p.me true F.h.1, w.lowLit p.me true F.h (r₀ C) (p.enc₁ F.om (r₀ C)), φ} ∪ F.rest)

/-- The residues of a binding (Definition 24.31), which are zone terms inside its set. -/
def IsRem (F : Binding A) (ξ : ZTerm A) : Prop :=
  (∃ j a, a ≠ p.enc₁ F.om j ∧ ξ = p.residueAtChunk F j a) ∨ ∃ φ, w.Terminal (!p.me) φ ∧ ξ = p.residueAtGrid F φ

theorem IsRem.piece {p : Datum w} {F : Binding A} (j a) (h : a ≠ p.enc₁ F.om j) : p.IsRem F (p.residueAtChunk F j a) :=
  .inl ⟨j, a, h, rfl⟩

theorem IsRem.final {p : Datum w} {F : Binding A} (φ) (h : w.Terminal (!p.me) φ) : p.IsRem F (p.residueAtGrid F φ) :=
  .inr ⟨φ, h, rfl⟩

/-- A state of the frame pair `g` (Definition 24.31): a prestate whose zone term and residues stay feasible under all
the cuts that they may still suffer. -/
structure IsState (g : Slot) (Y : Triple A) : Prop where
  /-- (Nesting): a bound side has the binding's helper as its frame, and the zone term lies inside that of the
  binding. -/
  nesting : ∀ a F, Y.F a = some F →
    g a = some (p.me, F.h) ∧ F.h.1.2 = a ∧ w.Feasible F.om.2 ∧ w.ztermSet Y.O ⊆ w.ztermSet F.om
  /-- (Cuts): the zone term stays feasible after a cut from each free side. -/
  cuts : ∀ a W W', p.Cuts (g a) (Y.F a) W → p.Cuts (g !a) (Y.F !a) W' → w.Feasible (Y.O.2 ∪ W Y.O.1 ∪ W' Y.O.1)
  /-- (Residues): a residue stays feasible after two cuts from the other side, one while that side is free and one after
  it has been bound to a helper. -/
  remainders : ∀ a F ξ W W', Y.F a = some F → p.IsRem F ξ → p.Cuts (g !a) (Y.F !a) W → p.SideWin (!a) W' →
    w.Feasible (ξ.2 ∪ W false ∪ W' false)

/-- The set T_ς of an option. Every window of a frame contains one of these sets. -/
noncomputable def optionSet : Opt C A → Finset X
  | .final φ => w.set φ
  | .extra K => w.meet K
  | .helper h om lam a => w.ztermSet om ∪ w.sys.low \ p.named h om ∪ w.ztermSet (true, w.coarse p.me h lam a true)

/-- The option is a helper's, and has the same zone term as the binding. This is case (ii) of Definition 24.32. -/
def SameZoneTerm (F : Binding A) (ς : Opt C A) : Prop := ∃ h lam a, ς = .helper h F.om lam a

open Classical in
/-- The old part O⁺ of the move that cuts the prestate `Y` by the option `ς` on the side `a` (Definition 24.32). On a
free side the zone term is cut. On a bound side it is kept whole if the option has the binding's zone term, and
otherwise a residue of the binding replaces it. (A bound side is never cut by a window of g_*.) -/
noncomputable def oldPart (Y : Triple A) (a : Bool) (ς : Opt C A) : ZTerm A :=
  match Y.F a, ς with
  | none, _ => Y.O.cut (w.win p.me ς)
  | some F, .final φ => p.residueAtGrid F φ
  | some _, .extra _ => Y.O
  | some F, .helper _ om _ _ =>
    if om = F.om then Y.O
    else p.residueAtChunk F (firstDifference (p.enc₁ om) (p.enc₁ F.om))
      (p.enc₁ om (firstDifference (p.enc₁ om) (p.enc₁ F.om)))

open Classical in
/-- The kept part of a move: what is left of the binding on the other side. -/
noncomputable def keptPart (Y : Triple A) (a : Bool) (ς : Opt C A) : Option (Binding A) :=
  match Y.F a with
  | none => (Y.F !a).map (.cut (w.win p.me ς))
  | some F => if SameZoneTerm F ς then Y.F !a else none

open Classical in
/-- The extra set E⁺ of a move. Its only purpose is to make two moves on opposite sides overlap
(`exists_feasible_in_moveSets`). -/
noncomputable def extra (Y : Triple A) (a : Bool) (ς : Opt C A) : Finset X :=
  match Y.F a with
  | none => ∅
  | some F => if SameZoneTerm F ς ∨ a = false then ∅ else p.bindingSet ((Y.F false).map (.cut (w.win p.me ς)))

/-- The set C(Y, a, ς) of a move, which consists of its old part, its kept part and its extra set. -/
noncomputable def moveSet (Y : Triple A) (a : Bool) (ς : Opt C A) : Finset X :=
  w.ztermSet (p.oldPart Y a ς) ∪ p.bindingSet (p.keptPart Y a ς) ∪ p.extra Y a ς

/-- The prestate after a move: the old part, the kept part, and the new binding `F` on the side of the move. -/
noncomputable def child (Y : Triple A) (a : Bool) (ς : Opt C A) (F : Binding A) : Triple A :=
  ⟨p.oldPart Y a ς, fun c => if c = a then some F else p.keptPart Y a ς⟩

variable {p}

@[simp] theorem bindingSet_none : p.bindingSet none = ∅ := rfl

@[simp] theorem stateSet_plain (t : ZTerm A) : p.stateSet (.plain t) = w.ztermSet t := by simp [stateSet, Triple.plain]

end Datum

end Pke.IndependentFactors.Noise
