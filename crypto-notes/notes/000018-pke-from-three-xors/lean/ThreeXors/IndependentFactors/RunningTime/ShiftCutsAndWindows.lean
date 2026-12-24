import ThreeXors.IndependentFactors.RunningTime.ComputingShiftSettings
import Foundations.PolyTime.Calculus.Tactic

/-! # Computing cuts, windows and tags

`ULedger` says that a setting and its naming (Definition 26.18) are computable in polynomial time. Then so are the cuts
and windows of Definition 26.19 and the tags of Definition 26.20. Nearly all of them are fixed formulas. The exception
is the window of a root of a renaming, which contains the window of an earlier vertex. That recursion has constant
depth, because each pass adds at most one renaming (`Ledger.Before.depth_le`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

/-- The number of renamings nested in a root, which is the depth of the recursion that gives its window. -/
def Root.depth {T : Setting} : Root T → ℕ
  | .ren _ _ r .. => r.depth + 1
  | _ => 0

/-- A root that exists before pass `n` nests at most `n` renamings. -/
theorem Ledger.Before.depth_le {S : Ledger} {n : ℕ} {r : Root S.toSetting} (h : S.Before n r) : r.depth ≤ n := by
  induction n generalizing r with
  | zero => cases r <;> first | exact le_rfl | exact h.elim
  | succ n ih =>
    obtain h | h := h
    · exact (ih h).trans n.le_succ
    · cases r <;> try exact Nat.zero_le _
      obtain ⟨-, d, hd, -, e⟩ := h
      exact Nat.succ_le_succ (ih (hd.node _ (List.mem_of_getElem? e)).1)

end Pke.IndependentFactors.Shift

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Noise Shift Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {S : α → Ledger} [∀ a, (S a).toSetting.IsCoded]

/-- A setting and all the maps of its naming (Definition 26.18) are computable in polynomial time. -/
structure ULedger (e : α → Unif.Tree) (S : α → Ledger) [∀ a, (S a).toSetting.IsCoded] : Prop where
  setting : USetting e fun a => (S a).toSetting
  nodes : PTime (ext e fun a => Node (S a).toSetting) fun q => (S q.1).nm.node q.2
  steps : PTime (ext e fun a => Node (S a).toSetting × List Bool) fun q => (S q.1).nm.step q.2.1 q.2.2
  words : PTime (ext e fun a => Debt (S a).toSetting) fun q => (S q.1).nm.word q.2
  pays : PTime (ext e fun a => Payee (S a).toSetting) fun q => (S q.1).nm.pay q.2
  kinds : PTime (ext e fun a => BatchFormat (S a).toSetting × (S a).Ty) fun q => (S q.1).nm.kind q.2.1 q.2.2
  tgts : PTime (ext e fun a => Tg (S a).toSetting) fun q => (S q.1).nm.tgt q.2
  tops : PTime (ext e fun a => Σ i, Tg (S a).toSetting × ((S a).stair i).TopProd (S a).Short) fun q =>
    (S q.1).nm.top q.2.1 q.2.2
  outs : PTime (ext e fun a => Σ i, Tg (S a).toSetting × (S a).PassShare i) fun q => (S q.1).nm.out q.2.1 q.2.2
  ty₀ : PTime e fun a => (S a).nm.ty₀

namespace ULedger

variable (h : ULedger e S) {i j : α → ℕ} {b : α → Bool} {u : ∀ a, Use (S a).toSetting} {ty : ∀ a, (S a).Ty}
  {y : ∀ a, Tg (S a).toSetting} {ν : ∀ a, Node (S a).toSetting} {r : ∀ a, Root (S a).toSetting}
  {d : ∀ a, Head (S a).toSetting} {π : ∀ a, Payee (S a).toSetting} {c : ∀ a, (S a).Cl} {β : ∀ a, (S a).Path}
  {x : ∀ a, Shift.Item (S a).toSetting} {g : ∀ a, Wire (S a).toSetting} {l : ∀ a, Lit (S a).Nd (S a).C}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : ULedger e' fun a => S (φ a) :=
  ⟨h.setting.pull φ hφ, h.nodes.pull _ (hφ.ext_map _), h.steps.pull _ (hφ.ext_map _), h.words.pull _ (hφ.ext_map _),
    h.pays.pull _ (hφ.ext_map _), h.kinds.pull _ (hφ.ext_map _), h.tgts.pull _ (hφ.ext_map _),
    h.tops.pull _ (hφ.ext_map _), h.outs.pull _ (hφ.ext_map _), h.ty₀.pull φ hφ⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : ULedger (ext e ι) fun q => S q.1 := h.pull _ ptree_ext
theorem restrict {P : α → Prop} : ULedger (sub e P) fun q => S q.1 := h.pull _ ptree_sub

attribute [ptime] setting ty₀

@[ptime] theorem node (hν : PTime e ν) : PTime e fun a => (S a).nm.node (ν a) :=
  h.nodes.subst (f := fun a => (S a).nm.node) hν
@[ptime] theorem step {w : α → List Bool} (hν : PTime e ν) (hw : PTime e w) :
    PTime e fun a => (S a).nm.step (ν a) (w a) := h.steps.pull (fun a => ⟨a, ν a, w a⟩) (hν.pair hw).ptree_ext
@[ptime] theorem word {d : ∀ a, Debt (S a).toSetting} (hd : PTime e d) : PTime e fun a => (S a).nm.word (d a) :=
  h.words.subst (f := fun a => (S a).nm.word) hd

/-- The index of an unknown. -/
@[ptime] theorem pay (hπ : PTime e π) : PTime e fun a => (S a).nm.pay (π a) :=
  h.pays.subst (f := fun a => (S a).nm.pay) hπ

/-- The number of a format and a type. -/
@[ptime] theorem kind {k : ∀ a, BatchFormat (S a).toSetting} (hk : PTime e k) (hty : PTime e ty) :
    PTime e fun a => (S a).nm.kind (k a) (ty a) := h.kinds.pull (fun a => ⟨a, k a, ty a⟩) (hk.pair hty).ptree_ext

/-- The name of a bin at the inputs. -/
@[ptime] theorem ptime_binName (hy : PTime e y) : PTime e fun a => (S a).nm.tgt (y a) :=
  h.tgts.subst (f := fun a => (S a).nm.tgt) hy
@[ptime] theorem top {z : ∀ a, Tg (S a).toSetting × ((S a).stair (i a)).TopProd (S a).Short} (hi : PTime e i)
    (hz : PTime e z) : PTime e fun a => (S a).nm.top (i a) (z a) :=
  h.tops.pull (fun a => ⟨a, i a, z a⟩) (PTree.self.node (PTree.node hi hz))
@[ptime] theorem out {z : ∀ a, Tg (S a).toSetting × (S a).PassShare (i a)} (hi : PTime e i) (hz : PTime e z) :
    PTime e fun a => (S a).nm.out (i a) (z a) :=
  h.outs.pull (fun a => ⟨a, i a, z a⟩) (PTree.self.node (PTree.node hi hz))

/-! ## Cuts -/

/-- The noise product of a batch and a type. -/
@[ptime] theorem plane (hu : PTime e u) (hty : PTime e ty) : PTime e fun a => (S a).plane (u a) (ty a) := by
  unfold Ledger.plane
  ptime

/-- The name that a bin has in that noise product. -/
@[ptime] theorem name (hu : PTime e u) (hty : PTime e ty) (hy : PTime e y) :
    PTime e fun a => (S a).name (u a) (ty a) (y a) := by
  unfold Ledger.name
  ptime
@[ptime] theorem ptime_productCut (hu : PTime e u) (hy : PTime e y) :
    PTime e fun a => (S a).productCut (u a) (y a) := by
  unfold Ledger.productCut
  ptime [USystem.coded]
@[ptime] theorem normCut (hu : PTime e u) (hy : PTime e y) : PTime e fun a => (S a).normCut (u a) (y a) := by
  unfold Ledger.normCut
  ptime [USystem.coded]
section
variable {D : ∀ a, Node (S a).toSetting → Finset (S a).X} (hu : PTime e u) (hj : PTime e j) (hc : PTime e c)
include hu hj hc

/-- The sources of the renaming at position `j` of a batch. -/
theorem renSrc : PTime e fun a => ((S a).renamingSets (u a) (j a) (c a) (D a)).src :=
  .pi_const (by rintro (_ | _) <;> simp only [Ledger.renamingSets] <;> ptime)

/-- Its codes. -/
theorem renCode : PTime e fun a => ((S a).renamingSets (u a) (j a) (c a) (D a)).code :=
  .pi_const (by rintro (_ | _) <;> simp only [Ledger.renamingSets] <;> ptime)

/-- The renaming at position `j` of a batch is computable at every computable vertex. -/
theorem uRenamingAt_renamingSets (hν : PTime e ν) :
    URenamingAt e (fun a => (S a).renamingSets (u a) (j a) (c a) (D a)) ν :=
  ⟨h.setting.law.toUCutWindows, h.renSrc hu hj hc, h.renCode hu hj hc, by unfold Ledger.renamingSets; ptime⟩
end

@[ptime] theorem rootCut (hr : PTime e r) : PTime e fun a => (S a).rootCut (r a) := by
  unfold Ledger.rootCut
  ptimes [URenamingAt.cut, uRenamingAt_renamingSets]

/-- The forest on the raw roots is computable at every computable root. -/
theorem uForestAt_rawForest {W : ∀ a, Root (S a).toSetting → Finset (S a).X} (hr : PTime e r) :
    UForestAt e (fun a => (S a).rawForest (W a)) r :=
  ⟨h.setting.law.toUCutWindows, h.setting.rootCls hr, h.rootCut hr, h.weaken.node (hr.weaken.pair .var),
    h.setting.srcs, h.setting.codes⟩

/-- The part of the window of a vertex that is added along its path. -/
@[ptime] theorem ta (hν : PTime e ν) : PTime e fun a => (S a).ta (ν a) := (h.uForestAt_rawForest hν.fst).ta hν.snd

/-! ## Windows -/

@[ptime] theorem pdec_isLeftLiteral (hi : PTime e i) (hty : PTime e ty) (hl : PTime e l) :
    PDec e fun a => (S a).IsLeftLiteral (i a) (ty a) (l a) := by
  unfold Ledger.IsLeftLiteral
  ptime

variable (hu : PTime e u) (hty : PTime e ty) (hy : PTime e y)

include hu hty hy in
/-- The left windows α of the sharing of a batch and a type, at a bin. -/
@[ptime] theorem shLeft {K : ∀ a, (S a).Short} (hK : PTime e K) :
    PTime e fun a => (S a).shLeft (u a) (ty a) (y a) (K a) := by
  unfold Ledger.shLeft
  ptime [USystem.meet]
include hu hty hy in
/-- Its right windows β. -/
@[ptime] theorem shRight {n : ∀ a, (S a).NodeSets} (hn : PTime e n) :
    PTime e fun a => (S a).shRight (u a) (ty a) (y a) (n a) := by
  unfold Ledger.shRight
  ptime [USystem.meet]
omit hy in
include hu hty in
/-- The sharing of a batch and a type is computable at every computable bin. -/
theorem sharing {O : α → Type} {ι : ∀ a, O a → Tg (S a).toSetting} {o : ∀ a, O a} (ho : PTime e fun a => ι a (o a)) :
    UOrigin e (fun a => (S a).sharing (u a) (ty a) (ι a)) o :=
  (h.setting.stair (Use.ptime_pass hu)).share h.setting.height _ (.lam h.setting.shorts (by ptime))
    (.lam h.setting.nodeSets (by ptime)) (by ptime) (by ptime)
include hu hty hy in
/-- The window of a symbol of a sharing. -/
theorem ptime_symbolWin {k : ∀ a, (S a).SIdx (u a).pass} (hk : PTime e k) :
    PTime e fun a => (((S a).sharing (u a) (ty a) id).sym (y a)).win (k a) :=
  (h.sharing hu hty (ι := fun _ => id) hy).win.app _ _ hk
include hu hty hy in
/-- The window of a piece of a share, which is that of the root that hides it. -/
theorem ptime_sharePieceWin {k : ∀ a, (S a).PassShare (u a).pass} {k' : ∀ a, (S a).PassPiece (u a).pass}
    (hk : PTime e k) (hk' : PTime e k') :
    PTime e fun a => ((S a).sharing (u a) (ty a) id).fstF (y a) (k a) (k' a) :=
  ((h.sharing hu hty (ι := fun _ => id) hy).fstF.app _ _ hk).app _ _ hk'

/-- The set B of a header. -/
@[ptime] theorem beSet (hd : PTime e d) : PTime e fun a => (S a).beSet (d a) := by
  unfold Ledger.beSet
  ptime [USystem.meet]

/-- What position `j` contributes to the window of a root of a normal form. -/
@[ptime] theorem ptime_normRootWinAt {d : ∀ a, Debt (S a).toSetting} {τ : ∀ a, List (Option (S a).Ty)}
    {k : ∀ a, List ((S a).LitSet × RComp (S a).toSetting)} (hd : PTime e d) (hτ : PTime e τ) (hk : PTime e k)
    (hj : PTime e j) : PTime e fun a => (S a).normRootWinAt (d a) (τ a) (k a) (j a) := by
  unfold Ledger.normRootWinAt
  ptime [USystem.meet, URenamingAt.left, uRenamingAt_renamingSets]

/-- The window of a root is computable if its renamings are nested to a bounded depth, by induction on that depth. -/
theorem rootWin (hr : PTime e r) (low : UConst e fun a => (r a).depth) : PTime e fun a => (S a).rootWin (r a) := by
  obtain ⟨n, le⟩ := low
  replace le : ∀ a, (r a).depth < n + 1 := fun a => Nat.lt_succ_of_le (le a)
  generalize n + 1 = n at le
  induction n generalizing α with
  | zero => exact PTree.self.congr fun a => absurd (le a) (Nat.not_lt_zero _)
  | succ n ih =>
    pcases hr <;> simp only [Ledger.rootWin]
    -- Only the root of a renaming calls for the induction.
    case h6 =>
      exact .union (.union (ih (by ptime) (by ptime) fun q => Nat.lt_of_succ_lt_succ
        ((congrArg Root.depth q.2).ge.trans_lt (le _))) (by ptime))
          (by ptime [URenamingAt.left, uRenamingAt_renamingSets])
    all_goals ptime [ptime_inf, ptime_symbolWin, ptime_sharePieceWin]

/-- The window of a vertex, under the same condition. -/
theorem win (hν : PTime e ν) (low : UConst e fun a => (ν a).1.depth) : PTime e fun a => (S a).win (ν a) :=
  (h.rootWin hν.fst low).union (h.ta hν)

/-- The window of a vertex in a tree of an item, whose root nests no renamings. -/
@[ptime] theorem itemWin {s : α → F2} (hx : PTime e x) (hs : PTime e s) (hβ : PTime e β) :
    PTime e fun a => (S a).win ((x a).root (s a), β a) := h.win (by ptime) (.const 0)
@[ptime] theorem leafWin {l : ∀ a, Leaf (S a).toSetting} (hl : PTime e l) : PTime e fun a => (S a).leafWin (l a) := by
  unfold Ledger.leafWin Lane.helperIndexOf Lane.coreAtoms Lane.inputHelperName
  ptimes
@[ptime] theorem wireWin (hg : PTime e g) : PTime e fun a => (S a).wireWin (g a) := by
  unfold Ledger.wireWin
  ptimes
@[ptime] theorem ptime_unknownWin (hπ : PTime e π) : PTime e fun a => (S a).unknownWin (π a) := by
  unfold Ledger.unknownWin
  ptimes

/-! ## Tags -/

@[ptime] theorem itemTag (hx : PTime e x) : PTime e fun a => (S a).itemTag (x a) := by
  unfold Ledger.itemTag
  ptimes
@[ptime] theorem stepTerm {k : ∀ a, Role (S a).Ty × (S a).Cmp} (hν : PTime e ν) (hk : PTime e k) :
    PTime e fun a => (S a).stepTerm (ν a) (k a) := by
  have := (h.uForestAt_rawForest (W := fun _ _ => ∅) hν.fst).cut hν.snd
  unfold Ledger.stepTerm
  ptime
@[ptime] theorem pathList (hx : PTime e x) (hβ : PTime e β) : PTime e fun a => (S a).pathList (x a) (β a) := by
  have : PTime e fun a => (0 : (S a).p.Ix → ℕ) := .lam (by ptime) (.const 0)
  unfold Ledger.pathList
  ptime
@[ptime] theorem wireTag (hg : PTime e g) : PTime e fun a => (S a).wireTag (g a) := by
  refine PTime.congr (f := fun a => match g a with
    | .slot (.tree i β) _ n _ => if n = 0 then .empty else (S a).pathList i β
    | .slot .. => .empty
    | .node i _ | .leaf (.tree i _) => (S a).itemTag i
    | _ => .empty) (by ptimes) fun a => ?_
  obtain _ | (_ | _ | _) | ⟨_ | _ | _, _, _ | _, _⟩ := g a <;> rfl
@[ptime] theorem ptime_unknownTag (hπ : PTime e π) (hb : PTime e b) :
    PTime e fun a => (S a).unknownTag (π a) (b a) := by
  unfold Ledger.unknownTag
  ptimes

end ULedger

end Pke.IndependentFactors.Time
