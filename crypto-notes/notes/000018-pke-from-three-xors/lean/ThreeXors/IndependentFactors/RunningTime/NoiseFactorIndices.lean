import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ToolsFromCodes
import Foundations.PolyTime.Calculus.Finset
import Foundations.PolyTime.Calculus.Tagged

/-! # Computing the unknown terms of the noise factors

`UGeo` says that the basic index sets of the noise factors can be listed, and their maps and windows computed, in
polynomial time. Then the names, boxes and links of Definition 25.5 and the unknown terms of Definition 25.7 can be
listed too, and the name, box and window of each unknown term are computable. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Lane.Geo

open Unif

/-- Encodings of the basic index sets of the noise factors. -/
class IsCoded {X : Type} (g : Geo X) : Type where
  [ln : Coded g.Ln] [frame : Coded g.G] [bit : Coded g.V] [leg : Coded g.Leg] [cont : Coded g.Cont]
  [site : Coded g.Site] [edge : Coded g.Ed] [root : Coded g.Root] [core : Coded g.Core]

attribute [instance_reducible, instance] IsCoded.ln IsCoded.frame IsCoded.bit IsCoded.leg IsCoded.cont IsCoded.site
  IsCoded.edge IsCoded.root IsCoded.core

section
variable {X : Type} (g : Geo X)

/-- The tuples for the unknown terms (I) of Definition 25.7, without their edge: a sink and a cofactor index with the
same frame. -/
abbrev RootArg : Type := {x : g.Root × g.Leg // g.rootFrame x.1 = g.frame (g.legLane x.2)}

/-- The tuples for the unknown terms (II), without their edge. -/
abbrev LegArg : Type :=
  {x : g.Prim × g.Core × g.Leg // g.helper (g.contLane x.1.1) false = g.frame (g.legLane x.2.2)}

/-- The tuples for the unknown terms (IV), without their edge and with the site of the tail. -/
abbrev TailArg : Type := {x : g.Pair × g.Core × g.Core × g.Site // g.next x.1.1 x.1.2 = some x.2.2.2}

/-- The tuples for the unknown terms (V), with the hidden bit that is read. -/
abbrev MaskArg : Type := {x : g.Pair × g.Core × g.Core × g.V // g.scal x.1.1 x.1.2 = some x.2.2.2}

/-- An edge name, a node pair, and a cofactor index whose frame is the helper of the name. -/
abbrev OptArg : Type :=
  {x : g.Pair × g.Core × g.Leg // g.helper (g.contLane (g.cont x.1.1)) true = g.frame (g.legLane x.2.2)}

/-- The tuples for the unknown terms (VI), with the hidden bit that is read. -/
abbrev BitArg : Type := {x : g.OptArg × g.V // g.scal x.1.1.1.1 x.1.1.1.2 = some x.2}

variable {g}

/-- The four kinds of unknown terms at stacks, as a disjoint union. -/
def VDebt.toSum : g.VDebt → g.RootArg ⊕ g.LegArg ⊕ (g.Prim × g.Core × g.Core × Bool) ⊕ g.TailArg
  | .root ρ d h => .inl ⟨(ρ, d), h⟩
  | .leg u l d h => .inr (.inl ⟨(u, l, d), h⟩)
  | .half u l l' a => .inr (.inr (.inl (u, l, l', a)))
  | .tail v l l' σ h => .inr (.inr (.inr ⟨(v, l, l', σ), h⟩))

/-- The three kinds of unknown terms at inputs, as a disjoint union. -/
def IDebt.toSum : g.IDebt → g.MaskArg ⊕ g.BitArg ⊕ g.Cont
  | .mask v l l' i h => .inl ⟨(v, l, l', i), h⟩
  | .leg v l d i h h' => .inr (.inl ⟨(⟨(v, l, d), h'⟩, i), h⟩)
  | .shift c => .inr (.inr c)

variable [g.IsCoded]

instance : Coded g.VDebt := .comap VDebt.toSum fun x y h => by cases x <;> cases y <;> simp_all [VDebt.toSum]
instance : Coded g.IDebt := .comap IDebt.toSum fun x y h => by cases x <;> cases y <;> simp_all [IDebt.toSum]

end

variable {α : Type} {e : α → Unif.Tree} {X β : α → Type} {g : ∀ a, Geo (X a)} [∀ a, (g a).IsCoded] [∀ a, Coded (β a)]

/-- A function of a computable unknown term at a stack is computable if it is so for each of the four kinds. -/
theorem VDebt.ptimeCases {y : ∀ a, (g a).VDebt} {f : ∀ a, (g a).VDebt → β a} (hy : PTime e y)
    (root : PTime (ext e fun a => (g a).RootArg) fun p => f p.1 (.root p.2.1.1 p.2.1.2 p.2.2))
    (leg : PTime (ext e fun a => (g a).LegArg) fun p => f p.1 (.leg p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2))
    (half : PTime (ext e fun a => (g a).Prim × (g a).Core × (g a).Core × Bool)
      fun p => f p.1 (.half p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (tail : PTime (ext e fun a => (g a).TailArg)
      fun p => f p.1 (.tail p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2 p.2.2)) : PTime e fun a => f a (y a) :=
  have code : PTime e fun a => (y a).toSum := hy
  have : PTime e fun a => Sum.elim (fun x => f a (.root x.1.1 x.1.2 x.2)) (Sum.elim
      (fun x => f a (.leg x.1.1 x.1.2.1 x.1.2.2 x.2)) (Sum.elim (fun x => f a (.half x.1 x.2.1 x.2.2.1 x.2.2.2))
        fun x => f a (.tail x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2))) (y a).toSum :=
    code.sumElim root <| PTime.var.sumElim leg⟪fun p => ⟨p.1.1, p.2⟩⟫ <|
      PTime.var.sumElim half⟪fun p => ⟨p.1.1.1, p.2⟩⟫ tail⟪fun p => ⟨p.1.1.1, p.2⟩⟫
  this.congr fun a => by cases y a <;> rfl

/-- A function of a computable unknown term at an input is computable if it is so for each of the three kinds. -/
theorem IDebt.ptimeCases {y : ∀ a, (g a).IDebt} {f : ∀ a, (g a).IDebt → β a} (hy : PTime e y)
    (mask : PTime (ext e fun a => (g a).MaskArg)
      fun p => f p.1 (.mask p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2 p.2.2))
    (leg : PTime (ext e fun a => (g a).BitArg)
      fun p => f p.1 (.leg p.2.1.1.1.1 p.2.1.1.1.2.1 p.2.1.1.1.2.2 p.2.1.2 p.2.2 p.2.1.1.2))
    (shift : PTime (ext e fun a => (g a).Cont) fun p => f p.1 (.shift p.2)) : PTime e fun a => f a (y a) :=
  have code : PTime e fun a => (y a).toSum := hy
  have : PTime e fun a => Sum.elim (fun x => f a (.mask x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)) (Sum.elim
      (fun x => f a (.leg x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.1.2 x.2 x.1.1.2)) fun c => f a (.shift c)) (y a).toSum :=
    code.sumElim mask <| PTime.var.sumElim leg⟪fun p => ⟨p.1.1, p.2⟩⟫ shift⟪fun p => ⟨p.1.1, p.2⟩⟫
  this.congr fun a => by cases y a <;> rfl

end Pke.IndependentFactors.Lane.Geo

namespace Pke.IndependentFactors.Time

open Pke.Keys Lane Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X : α → Type} [∀ a, Coded (X a)]

/-- The basic index sets of the noise factors can be listed, and the windows and the maps between these sets computed,
in polynomial time. -/
structure UGeo (e : α → Unif.Tree) (g : ∀ a, Geo (X a)) [∀ a, (g a).IsCoded] : Prop where
  frames : Unif.Listed e fun a => (g a).G
  bits : Unif.Listed e fun a => (g a).V
  edges : Unif.Listed e fun a => (g a).Ed
  cores : Unif.Listed e fun a => (g a).Core
  frame : PTime e fun a => (g a).frame
  helper : PTime e fun a => (g a).helper
  legLane : PTime e fun a => (g a).legLane
  contLane : PTime e fun a => (g a).contLane
  legWin : PTime e fun a => (g a).legWin
  contWin : PTime e fun a => (g a).contWin
  v₀ : PTime e fun a => (g a).v₀
  cont : PTime e fun a => (g a).cont
  tagWin : PTime e fun a => (g a).tagWin
  scal : PTime e fun a => (g a).scal
  next : PTime e fun a => (g a).next
  hwin : PTime e fun a => (g a).hwin
  rootFrame : PTime e fun a => (g a).rootFrame
  siteHalf : PTime e fun a => (g a).siteHalf
  /-- The sites of the unknown terms (I). -/
  root : PTime (ext e fun a => (g a).RootArg) fun p => (g p.1).siteRoot p.2.1.1 p.2.1.2 p.2.2
  /-- The sites of the unknown terms (II). -/
  leg : PTime (ext e fun a => (g a).LegArg) fun p => (g p.1).siteLeg p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2
  /-- The factor contents of the unknown terms (VI). -/
  opt : PTime (ext e fun a => (g a).OptArg) fun p => (g p.1).optCont p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2

namespace UGeo

attribute [ptime] frames bits edges cores frame helper legLane contLane legWin contWin v₀ cont tagWin scal next hwin
  rootFrame siteHalf

variable {g : ∀ a, Geo (X a)} [∀ a, (g a).IsCoded] (h : UGeo e g) {n : ∀ a, (g a).Name} {x : ∀ a, (g a).Cell}
  {r : ∀ a, (g a).PRoot} {y : ∀ a, (g a).VDebt} {z : ∀ a, (g a).IDebt} {d : ∀ a, (g a).Debt}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UGeo e' fun a => g (φ a) :=
  ⟨h.frames.pull φ hφ, h.bits.pull φ hφ, h.edges.pull φ hφ, h.cores.pull φ hφ, h.frame.pull φ hφ, h.helper.pull φ hφ,
    h.legLane.pull φ hφ, h.contLane.pull φ hφ, h.legWin.pull φ hφ, h.contWin.pull φ hφ, h.v₀.pull φ hφ,
    h.cont.pull φ hφ, h.tagWin.pull φ hφ, h.scal.pull φ hφ, h.next.pull φ hφ, h.hwin.pull φ hφ,
    h.rootFrame.pull φ hφ, h.siteHalf.pull φ hφ, h.root.pull _ (hφ.ext_map _), h.leg.pull _ (hφ.ext_map _),
    h.opt.pull _ (hφ.ext_map _)⟩

/-- The noise factors can be listed. -/
@[ptime] theorem lanes : Unif.Listed e fun a => (g a).Ln := h.frame.listed

/-- The cofactor indices can be listed. -/
@[ptime] theorem legs : Unif.Listed e fun a => (g a).Leg := h.legLane.listed

/-- The factor contents can be listed. -/
@[ptime] theorem conts : Unif.Listed e fun a => (g a).Cont := h.contLane.listed
@[ptime] theorem sites : Unif.Listed e fun a => (g a).Site := h.cont.listed

/-- The sinks can be listed. -/
@[ptime] theorem roots : Unif.Listed e fun a => (g a).Root := h.rootFrame.listed
@[ptime] theorem listed_termsAtStacks : Unif.Listed e fun a => (g a).VDebt :=
  .of_range (φ := fun _ => Geo.VDebt.toSum) (l := fun _ => allOf _) (fun _ _ => rfl) (.allOf (by ptime)) fun _ b =>
    iff_of_true (mem_allOf b) (by
      rcases b with ⟨_, h⟩ | ⟨_, h⟩ | _ | ⟨_, h⟩
      exacts [⟨.root _ _ h, rfl⟩, ⟨.leg _ _ _ h, rfl⟩, ⟨.half .., rfl⟩, ⟨.tail _ _ _ _ h, rfl⟩])
@[ptime] theorem listed_termsAtInputs : Unif.Listed e fun a => (g a).IDebt :=
  .of_range (φ := fun _ => Geo.IDebt.toSum) (l := fun _ => allOf _) (fun _ _ => rfl) (.allOf (by ptime)) fun _ b =>
    iff_of_true (mem_allOf b) (by
      rcases b with ⟨_, h⟩ | ⟨⟨⟨_, h'⟩, _⟩, h⟩ | _
      exacts [⟨.mask _ _ _ _ h, rfl⟩, ⟨.leg _ _ _ _ h h', rfl⟩, ⟨.shift _, rfl⟩])
theorem names : Unif.Listed e fun a => (g a).Name := by ptime

/-- The boxes can be listed. -/
theorem cells : Unif.Listed e fun a => (g a).Cell := by ptime

/-- The links can be listed. -/
theorem pRoots : Unif.Listed e fun a => (g a).PRoot := by ptime

/-- All unknown terms can be listed. -/
theorem debts : Unif.Listed e fun a => (g a).Debt := by ptime

/-- The noise factor of a name. -/
@[ptime] theorem lane (hn : PTime e n) : PTime e fun a => (g a).lane (n a) := by
  unfold Geo.lane
  ptime

/-- The helper frame of a name. -/
@[ptime] theorem nameFrame (hn : PTime e n) : PTime e fun a => (g a).nameFrame (n a) :=
  have kind : PTime e fun a => (g a).kind (n a) :=
    .sumCases (f := fun a => (g a).kind) hn (.const true) (.const false)
  .app _ _ (.app _ _ h.helper (h.lane hn)) kind

/-- The window of a box. -/
@[ptime] theorem cellWin (hx : PTime e x) : PTime e fun a => (g a).cellWin (x a) := by
  unfold Geo.cellWin
  ptime

/-- The noise factor of a box. -/
@[ptime] theorem cellLane [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] (hx : PTime e x) :
    PTime e fun a => (g a).cellLane (x a) := by
  unfold Geo.cellLane
  ptime

/-- The window of a link table. -/
@[ptime] theorem pWin (hr : PTime e r) : PTime e fun a => (g a).pWin (r a) := by
  unfold Geo.pWin
  ptime
@[ptime] theorem carrier [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] (hn : PTime e n) :
    PTime e fun a => (g a).carrier (n a) := by
  unfold Geo.carrier
  ptime

/-- The site of an unknown term at a stack. -/
@[ptime] theorem site (hy : PTime e y) : PTime e fun a => (y a).site := by
  have := h.root
  have := h.leg
  unfold Geo.VDebt.site
  ptimes

/-- The input name of an unknown term at an input. -/
@[ptime] theorem prim (hz : PTime e z) : PTime e fun a => (z a).prim := by
  have := h.opt
  unfold Geo.IDebt.prim
  ptimes

/-- The name at which an unknown term is cancelled. -/
@[ptime] theorem target (hd : PTime e d) : PTime e fun a => Geo.target (d a) :=
  .sumCases (f := fun _ => Geo.target) hd
    (show PTime _ fun p : Σ a, (g a).VDebt × (g a).Ed => (.inl (p.2.1.site, p.2.2) : (g p.1).Name) by ptime)
    (show PTime _ fun p : Σ a, (g a).IDebt => (.inr p.2.prim : (g p.1).Name) by ptime)

variable [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

omit h [∀ a, Coded (X a)] in
/-- The box that an unknown term opens. -/
@[ptime] theorem cell (hd : PTime e d) : PTime e fun a => (g a).debts.cell (d a) := by
  refine hd.sumElim ?_ ?_
  · unfold Geo.VDebt.cell
    ptimes
  · unfold Geo.IDebt.cell
    ptimes

/-- The window of the known table of an unknown term. -/
@[ptime] theorem debtWin (hX : Unif.Listed e X) (hd : PTime e d) : PTime e fun a => Geo.debtWin (d a) := by
  have := h.root
  have := h.leg
  refine .sumCases (f := fun _ => Geo.debtWin) hd ?_ ?_
  · refine Geo.VDebt.ptimeCases (f := fun (p : Σ a, (g a).VDebt × (g a).Ed) y => Geo.debtWin (.inl (y, p.2.2)))
      PTime.var.fst ?_ ?_ ?_ ?_ <;> unfold Geo.debtWin Geo.VDebt.site <;> ptime
  · refine Geo.IDebt.ptimeCases (f := fun (p : Σ a, (g a).IDebt) y => Geo.debtWin (.inr y)) .var ?_ ?_ ?_ <;>
      unfold Geo.debtWin <;> ptime

end UGeo

end Pke.IndependentFactors.Time
