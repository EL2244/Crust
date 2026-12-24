import NoAdvice.Shifts.Rules

/-! # The summands of the noise factors

Three XORs writes each revealed table of the noise factors as a sum of *atoms*, which are posts, values and masks. Apart
from the coins of the sharing, every key has a *slot*, and the atoms that it hides are the *parts* of its slot. Here
the atoms are listed, with their spaces, their ranks in the hybrid argument, and the revealed tables to which they
belong. Together with `LaneBoards`, this is Proposition 19.2(a). -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

/-- Codes for the indices of the five tools. -/
class LanesCoded {X : Type} [Fintype X] [DecidableEq X] (T : Lane.Setting X) : Type where
  [geo : T.toGeo.IsCoded] [shareL : Coded T.share.L] [shareJ : Coded T.share.J]
  [openL : Coded T.opening.L] [openPost : ∀ x, Coded (T.opening.Post x)] [openComp : Coded T.opening.Comp]
  [normL : Coded T.norm.L] [normPost : ∀ x, Coded (T.norm.Post x)] [normComp : Coded T.norm.Comp]
  [secondL : Coded T.second.L] [secondPost : ∀ x, Coded (T.second.Post x)] [secondComp : Coded T.second.Comp]
  [thirdL : Coded T.third.L] [thirdPost : ∀ x, Coded (T.third.Post x)] [thirdComp : Coded T.third.Comp]

open LanesCoded in
attribute [instance_reducible, instance] geo shareL shareJ openL openPost openComp normL normPost normComp secondL
  secondPost secondComp thirdL thirdPost thirdComp

section
variable {X : Type} [Fintype X] [DecidableEq X] (T : Lane.Setting X)

instance partCoded [LanesCoded T] : ∀ t, Coded (T.Part t)
  | .cell x => (inferInstance : Coded (Option (T.opening.Post x)))
  | .debt d => LanesCoded.normPost d
  | .pair v => LanesCoded.secondPost v
  | .side j => LanesCoded.thirdPost j
  | .root _ | .frame _ | .lane _ => (inferInstance : Coded Unit)

/-- An atom has the rank of the key that hides it. The coins of the sharing have rank 2. -/
def atomRank (c : T.V → F2) : T.Atom → ℕ := Sum.elim (fun x => Lane.slotRank c x.1) fun _ => 2

end

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X I : α → Type} [∀ a, Fintype (X a)]

/-- A property of families of slots that passes to disjoint unions is checked on the seven kinds of slots. -/
theorem slotCases [∀ a, DecidableEq (X a)] (T : ∀ a, Lane.Setting (X a)) [∀ a, LanesCoded (T a)]
    (P : ∀ (ι : α → Type) (_ : ∀ a, Coded (ι a)), (∀ a, ι a → (T a).Slot) → Prop)
    (sum : ∀ {ι κ : α → Type} [i : ∀ a, Coded (ι a)] [k : ∀ a, Coded (κ a)] (t : ∀ a, ι a ⊕ κ a → (T a).Slot),
      P ι i (fun a x => t a (.inl x)) → P κ k (fun a x => t a (.inr x)) → P _ (fun _ => inferInstance) t)
    (root : P (fun a => (T a).PRoot) (fun _ => inferInstance) fun _ x => .root x)
    (cell : P (fun a => (T a).Cell) (fun _ => inferInstance) fun _ x => .cell x)
    (debt : P (fun a => (T a).Debt) (fun _ => inferInstance) fun _ x => .debt x)
    (pair : P (fun a => (T a).Pair) (fun _ => inferInstance) fun _ x => .pair x)
    (side : P (fun a => (T a).share.J) (fun _ => inferInstance) fun _ x => .side x)
    (frame : P (fun a => (T a).G) (fun _ => inferInstance) fun _ x => .frame x)
    (lane : P (fun a => (T a).Ln × Bool) (fun _ => inferInstance) fun _ x => .lane x) :
    P (fun a => (T a).Slot) (fun _ => inferInstance) fun _ t => t :=
  sum _ root <| sum _ cell <| sum _ debt <| sum _ pair <| sum _ side <| sum _ frame lane

variable [∀ a, Coded (X a)] [∀ a, Coded (I a)]

/-- Spaces that are indexed by a disjoint union, and by one more variable, are spanned on each part. -/
theorem uSpan_sumCases_ext {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] {δ : ∀ a, ι a ⊕ κ a → Type}
    [∀ a s, Coded (δ a s)] (V : ∀ a s, δ a s → Keys.Sub (X a))
    (left : USpan (ext (ext e ι) fun p => δ p.1 (.inl p.2)) fun q => V q.1.1 (.inl q.1.2) q.2)
    (right : USpan (ext (ext e κ) fun p => δ p.1 (.inr p.2)) fun q => V q.1.1 (.inr q.1.2) q.2) :
    USpan (ext (ext e fun a => ι a ⊕ κ a) fun p => δ p.1 p.2) fun q => V q.1.1 q.1.2 q.2 := by
  obtain ⟨l, hl, spanL⟩ := left
  obtain ⟨r, hr, spanR⟩ := right
  obtain ⟨L, hL, eqL⟩ := exists_total hl
  obtain ⟨R, hR, eqR⟩ := exists_total hr
  -- The code of the parameter, without the tag that tells the two parts apart.
  let bare (q : Σ p : Σ a, ι a ⊕ κ a, δ p.1 p.2) : Unif.Tree := .node (.node (e q.1.1) (enc q.1.2).snd) (enc q.2)
  have time : PTime (ext (ext e fun a => ι a ⊕ κ a) fun p => δ p.1 p.2) bare :=
    (PTree.self.fst.fst.node PTree.self.fst.snd.snd).node PTree.self.snd
  have both : PTime (ext (ext e fun a => ι a ⊕ κ a) fun p => δ p.1 p.2)
      fun q => q.1.2.elim (fun _ => L (bare q)) fun _ => R (bare q) :=
    PTime.var.weaken.sumElim (hL.call time).weaken (hR.call time).weaken
  refine ⟨fun | ⟨⟨a, .inl x⟩, d⟩ => l ⟨⟨a, x⟩, d⟩ | ⟨⟨a, .inr x⟩, d⟩ => r ⟨⟨a, x⟩, d⟩, PTree.congr both ?_, ?_⟩ <;>
    rintro ⟨⟨a, x | x⟩, d⟩
  exacts [(eqL ⟨⟨a, x⟩, d⟩).symm, (eqR ⟨⟨a, x⟩, d⟩).symm, spanL ⟨⟨a, x⟩, d⟩, spanR ⟨⟨a, x⟩, d⟩]

/-- The aggregate and the window of every post are computed. -/
structure UBoard (e : α → Unif.Tree) (b : ∀ a, Board (X a) (I a)) [∀ a, Coded (b a).L] [∀ a o, Coded ((b a).Post o)] :
    Prop where
  letters : Unif.Listed e fun a => (b a).L
  letter : PTime (ext e I) fun p => (b p.1).letter p.2
  win : PTime (ext e I) fun p => (b p.1).win p.2

omit [∀ a, Fintype (X a)] in
theorem UBoard.pull {b : ∀ a, Board (X a) (I a)} [∀ a, Coded (b a).L] [∀ a o, Coded ((b a).Post o)] (h : UBoard e b)
    (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UBoard e' fun a => b (φ a) :=
  ⟨h.letters.pull φ hφ, h.letter.pull _ (hφ.ext_map I), h.win.pull _ (hφ.ext_map I)⟩

variable [∀ a, DecidableEq (X a)]

theorem UBoard.span {b : ∀ a, Board (X a) (I a)} [∀ a, Coded (b a).L] [∀ a o, Coded ((b a).Post o)] (h : UBoard e b)
    (hZ : Unif.Listed e fun a => X a → F2) :
    USpan (ext (ext e I) fun p => (b p.1).Post p.2) fun q => Bl ((b q.1.1).win q.1.2 q.2) :=
  uSpan_blind (by ptime) h.win.unlam

/-- Everything about the noise factors that does not depend on keys is computed. -/
structure ULanes (e : α → Unif.Tree) (T : ∀ a, Lane.Setting (X a)) [∀ a, LanesCoded (T a)] : Prop where
  points : Unif.Listed e fun a => X a → F2
  geo : UGeo e fun a => (T a).toGeo
  rank : PTime e fun a => (T a).rank
  H₀ : USpan (ext e fun a => (T a).G) fun p => (T p.1).H₀ p.2
  Q₀ : USpan (ext e fun a => (T a).Ln × Bool) fun p => (T p.1).Q₀ p.2.1 p.2.2
  opening : UBoard e fun a => (T a).opening.toBoard
  norm : UBoard e fun a => (T a).norm.toBoard
  second : UBoard e fun a => (T a).second.toBoard
  third : UBoard e fun a => (T a).third.toBoard
  normPairs : UPairs e fun a => (T a).debts.pairs (T a).opening
  secondPairs : UPairs e fun a => .ofComps (T a).Pair (T a).norm.Comp fun v => (T a).mid (.inl v)
  sharePairs : UPairs e fun a => .ofComps (T a).Prim (T a).norm.Comp fun u => (T a).mid (.inr u)
  thirdPairs : UPairs e fun a => (T a).share.sides
  openComps : Unif.Listed e fun a => (T a).opening.Comp
  normComps : Unif.Listed e fun a => (T a).norm.Comp
  normSrc : PTime e fun a => (T a).norm.src
  secondSrc : PTime e fun a => (T a).second.src
  thirdSrc : PTime e fun a => (T a).third.src
  secondComp : PTime e fun a => ⇑(T a).secondComp
  thirdComp : PTime e fun a => ⇑(T a).thirdComp
  shared : Unif.Listed e fun a => (T a).share.L
  spaces : USpan (ext e fun a => (T a).share.L) fun p => (T p.1).share.space p.2
  org : PTime e fun a => (T a).share.org
  side : PTime e fun a => (T a).share.side

namespace ULanes
variable {T : ∀ a, Lane.Setting (X a)} [∀ a, LanesCoded (T a)]

omit [∀ a, Coded (X a)] in
@[ptime] theorem kind {n : ∀ a, (T a).Name} (hn : PTime e n) : PTime e fun a => (T a).kind (n a) :=
  .sumCases (f := fun a => (T a).kind) hn (.const true) (.const false)

variable (h : ULanes e T)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : ULanes e' fun a => T (φ a) :=
  ⟨h.points.pull φ hφ, h.geo.pull φ hφ, h.rank.pull φ hφ, h.H₀.pull _ (hφ.ext_map fun a => (T a).G),
    h.Q₀.pull _ (hφ.ext_map fun a => (T a).Ln × Bool), h.opening.pull φ hφ, h.norm.pull φ hφ, h.second.pull φ hφ,
    h.third.pull φ hφ, h.normPairs.pull φ hφ, h.secondPairs.pull φ hφ, h.sharePairs.pull φ hφ, h.thirdPairs.pull φ hφ,
    h.openComps.pull φ hφ, h.normComps.pull φ hφ, h.normSrc.pull φ hφ, h.secondSrc.pull φ hφ,
    h.thirdSrc.pull φ hφ, h.secondComp.pull φ hφ, h.thirdComp.pull φ hφ, h.shared.pull φ hφ,
    h.spaces.pull _ (hφ.ext_map fun a => (T a).share.L), h.org.pull φ hφ, h.side.pull φ hφ⟩

attribute [ptime] geo rank normPairs secondPairs sharePairs thirdPairs openComps normComps normSrc secondSrc thirdSrc
  shared org side

@[ptime] theorem products : Unif.Listed e fun a => (T a).share.J := h.org.listed

theorem letters : Unif.Listed e fun a => (T a).Letter :=
  h.opening.letters.sum (h.norm.letters.sum (h.second.letters.sum (h.shared.sum (h.third.letters.sum (by ptime)))))

theorem shown : Unif.Listed e fun a => (T a).Shown := h.letters.sum (by ptime)

/-! ## The revealed table to which an atom belongs -/

theorem cellClass : PTime (ext e fun a => (T a).Cell) fun p => (T p.1).cellClass p.2 := by
  have geo := h.geo.pull _ (ptree_ext (ι := fun a => (T a).Name × (T a).Core × Bool))
  have named : PTime (ext e fun a => (T a).Name × (T a).Core × Bool) fun p => (T p.1).cellClass (.inr (.inr p.2)) :=
    PTime.constCases (β := fun p : Σ a, (T a).Name × (T a).Core × Bool => (T p.1).Shown)
      (f := fun b p => (T p.1).cellClass (.inr (.inr (p.2.1, p.2.2.1, b))))
      (fun | false => (geo.nameFrame PTime.var.fst).inl.inr.inr.inr
           | true => ((geo.lane PTime.var.fst).pair (kind PTime.var.fst)).inr.inr.inr.inr) PTime.var.snd.snd
  have leg : PTime (ext e fun a => (T a).Leg) fun p => (T p.1).cellClass (.inl p.2) := h.geo.legLane.unlam.inl.inr
  have cont : PTime (ext e fun a => (T a).Cont) fun p => (T p.1).cellClass (.inr (.inl p.2)) :=
    h.geo.contLane.unlam.inl.inr.inr
  exact ptree_sumCases (f := fun p : Σ a, (T a).Cell => enc ((T p.1).cellClass p.2)) leg (ptree_sumCases cont named)

theorem partClass : PTime (ext e fun a => (T a).Slot) fun p => (T p.1).partClass p.2 := by
  have root : PTime (ext e fun a => (T a).PRoot) fun p => (T p.1).pLetter p.2 := by unfold Lane.Setting.pLetter; ptime
  have cell : PTime (ext e fun a => (T a).Cell) fun p (o : Option ((T p.1).opening.Post p.2)) =>
      o.elim ((T p.1).cellClass p.2) fun i => .inl (.inl ((T p.1).opening.letter p.2 i)) :=
    .lam h.opening.letter.listed.option <| PTime.var.optionElim h.cellClass.weaken
      (h.opening.letter.weaken.unlam.inl.inl)
  refine slotCases T (fun ι _ t => PTime (ext e ι) fun p => (T p.1).partClass (t p.1 p.2))
    (fun t => ptree_sumCases (f := fun p => enc ((T p.1).partClass (t p.1 p.2)))) ?_ cell ?_ ?_ ?_ ?_ ?_
  · exact .lam (.const Unit) root.weaken.inr.inr.inr.inr.inr.inl
  · exact .lam h.norm.letter.listed h.norm.letter.unlam.inl.inr.inl
  · exact .lam h.second.letter.listed h.second.letter.unlam.inl.inr.inr.inl
  · exact .lam h.third.letter.listed h.third.letter.unlam.inl.inr.inr.inr.inr.inl
  · exact .lam (.const Unit) PTime.var.weaken.inl.inr.inr.inr
  · exact .lam (.const Unit) PTime.var.weaken.inr.inr.inr.inr

theorem atoms : Unif.Listed e fun a => (T a).Atom :=
  (Unif.Listed.sigma (δ := fun a => (T a).Part) (by ptime) h.partClass.listed).sum h.shared

theorem atomClass : PTime e fun a => (T a).atomClass :=
  .lam h.atoms <| ptree_sumCases (f := fun p : Σ a, (T a).Atom => enc ((T p.1).atomClass p.2))
    (h.partClass.unlam.pull _ (ptree_ext_sigma (δ := fun a => (T a).Part)))
    (by ptime : PTime (ext e fun a => (T a).share.L) fun p => (.inl (.inr (.inr (.inr (.inl p.2)))) : (T p.1).Shown))

/-! ## Spaces -/

theorem partSpace : USpan (ext (ext e fun a => (T a).Slot) fun p => (T p.1).Part p.2)
    fun q => (T q.1.1).partSpace q.1.2 q.2 := by
  have hZ := h.points
  have root : USpan (ext (ext e fun a => (T a).PRoot) fun _ => Unit) fun q => Bl ((T q.1.1).pWin q.1.2) := by ptime
  have cell : USpan (ext (ext e fun a => (T a).Cell) fun p => Option ((T p.1).opening.Post p.2))
      fun q => Bl (q.2.elim ((T q.1.1).cellWin q.1.2) ((T q.1.1).opening.win q.1.2)) := by
    have := h.opening.win
    ptime
  exact slotCases T
    (fun ι _ t => USpan (ext (ext e ι) fun p => (T p.1).Part (t p.1 p.2))
      fun q => (T q.1.1).partSpace (t q.1.1 q.1.2) q.2)
    (fun t => uSpan_sumCases_ext fun a s => (T a).partSpace (t a s)) root cell (h.norm.span hZ) (h.second.span hZ)
    (h.third.span hZ) (h.H₀.pull _ (ptree_ext (ι := fun _ => Unit)) :) (h.Q₀.pull _ (ptree_ext (ι := fun _ => Unit)) :)

theorem atomSpace : USpan (ext e fun a => (T a).Atom) fun p => (T p.1).atomSpace p.2 :=
  uSpan_sumCases (X := X) (V := fun p : Σ a, (T a).Atom => (T p.1).atomSpace p.2)
    (h.partSpace.pull _ (ptree_ext_sigma (δ := fun a => (T a).Part)) :) h.spaces

theorem atomCoins : Coins (ext e fun a => (T a).Atom) fun p => (T p.1).atomSpace p.2 :=
  have := h.points
  .subspace h.atomSpace (by ptime)

/-- The space of a revealed table is the sum of the spaces of its atoms. -/
theorem space : USpan (ext e fun a => (T a).Shown) fun p => (T p.1).space p.2 :=
  (uSpan_fibers (X := X) (V := fun p : Σ a, (T a).Atom => (T p.1).atomSpace p.2) h.atomClass h.atomSpace).congr
    fun p => (T p.1).space_eq p.2

/-! ## Ranks -/

theorem slotRank {c : ∀ a, (T a).V → F2} (hc : PTime e c) : PTime e fun a => Lane.slotRank (c a) := by
  have top := ptime_sup (f := fun a => (T a).rank) (.univ h.geo.sites) h.rank.unlam
  refine PTime.congr (β := fun a => (T a).Slot → ℕ) (f := fun a => let top := 4 * Finset.univ.sup (T a).rank
    Sum.elim (Sum.elim (fun x => 4 * (T a).rank x.1.1 + 5) fun x => if x.2.2 = c a x.1.2 then top + 9 else 0) <|
    Sum.elim (Sum.elim (fun _ => top + 10) <| Sum.elim (fun _ => top + 10)
      fun y => y.1.elim (fun v => 4 * (T a).rank v.1 + 4) fun _ => top + 8) <|
    Sum.elim (Sum.elim (fun y => 4 * (T a).rank y.1.site + 7) fun _ => 3) <|
    Sum.elim (fun v => 4 * (T a).rank v.1 + 6) <|
    Sum.elim (fun j => if (T a).share.side j = c a ((T a).share.org j).2 then top + 10 else 1) fun _ => top + 10)
    (by ptime) fun a => funext ?_
  rintro ((_ | _) | (_ | _ | ⟨_ | _, _⟩) | (_ | _) | _ | _ | _ | _) <;> rfl

theorem atomRank {c : ∀ a, (T a).V → F2} (hc : PTime e c) : PTime e fun a => atomRank (T a) (c a) :=
  .lam h.atoms <| PTime.var.sumElim ((h.slotRank hc).weaken.weaken.app _ _ PTime.var.sigmaFst) (.const 2)

end ULanes

end NoAdvice.Shifts
