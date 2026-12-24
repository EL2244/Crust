import ThreeXors.IndependentFactors.RunningTime.CopiesAndOpenings
import ThreeXors.IndependentFactors.RunningTime.NoiseFactorIndices
import ThreeXors.IndependentFactors.RunningTime.StagesOfSharing
import ThreeXors.IndependentFactors.RunningTime.TargetsOfCodes

/-! # The spaces of the aggregates of the noise factors

The aggregates of the five gadgets in Construction 25.10, and those in which the links are posted, can be listed with
generators of their spaces in polynomial time (`UCoding.seedSpace`). This needs tables of polynomial length, a constant
number of stages, and computable codes, classes and names. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Lane Unif Classical

/-- Encodings of the sorts, the classes, the indices of the products of pads, and the index sets of the sharings. -/
class Lane.Coding.IsCoded {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] {g : Geo X}
    {σ : System Nd C X} (κ : Coding g σ) : Type where
  [sort : Coded κ.Sr] [cls : Coded κ.Cl] [index : Coded κ.J] [fall : ∀ s, (κ.fall s).IsCoded]

attribute [instance_reducible, instance] Lane.Coding.IsCoded.sort Lane.Coding.IsCoded.cls Lane.Coding.IsCoded.index
  Lane.Coding.IsCoded.fall

noncomputable instance {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] {g : Geo X}
    {σ : System Nd C X} [Coded Nd] (κ : Coding g σ) [κ.IsCoded] : Coded κ.opening.Comp :=
  inferInstanceAs (Coded (κ.full.Node × κ.full.Node))

noncomputable instance {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] {g : Geo X} [g.IsCoded]
    {σ : System Nd C X} [Coded Nd] (κ : Coding g σ) [κ.IsCoded] (s : κ.Sr) : (κ.listed s).IsCoded :=
  Fall.instIsCodedFall ..

namespace Time

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {g : ∀ a, Geo (X a)} [∀ a, (g a).IsCoded] {σ : ∀ a, System (Nd a) (C a) (X a)}

/-- The gadgets of the noise factors have a constant number of stages, and the codes, classes and names that enter the
windows of their posts are computable in polynomial time. The other names are not needed. -/
structure UCoding (e : α → Unif.Tree) (κ : ∀ a, Coding (g a) (σ a)) [∀ a, (κ a).IsCoded] : Prop where
  geo : UGeo e g
  sys : USystem e σ
  indices : Unif.Listed e fun a => (κ a).J
  classes : Unif.Listed e fun a => (κ a).Cl
  steps : Unif.Listed e fun a => Step (κ a).m
  stages : ∃ b, ∀ a, (κ a).b = b
  sort : PTime e fun a => (κ a).sort
  cls : PTime e fun a => (κ a).cls
  /-- The two codes of the opening, for each sort. -/
  rename : PTime e fun a => (κ a).rename
  /-- The code of the first copy, for each sort. -/
  scratch : PTime e fun a => (κ a).scratch
  fall : UFall (ext e fun a => (κ a).Sr) fun p => (κ p.1).fall p.2
  /-- The bit string of each unknown term. -/
  bits : PTime e fun a => (κ a).bits
  /-- The name of a box at a string. -/
  home : PTime (ext e fun a => (g a).Cell × Word (κ a).m) fun p => (κ p.1).home p.2.1 p.2.2
  name : PTime e fun a => (κ a).name
  /-- Words for the components of the products that are shared. -/
  comp : UNaming e fun a => (κ a).comp

namespace UCoding

variable {κ : ∀ a, Coding (g a) (σ a)} [∀ a, (κ a).IsCoded] (h : UCoding e κ)
include h

theorem sorts : Unif.Listed e fun a => (κ a).Sr := h.scratch.listed

/-- The whole tree is computable. -/
theorem full : UPadTree e fun a => (κ a).full := uPadTree_padTree h.sys h.indices h.sys.last

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UCoding e' fun a => κ (φ a) :=
  ⟨h.geo.pull φ hφ, h.sys.pull φ hφ, h.indices.pull φ hφ, h.classes.pull φ hφ, h.steps.pull φ hφ,
    h.stages.imp fun _ eq a => eq (φ a), h.sort.pull φ hφ, h.cls.pull φ hφ, h.rename.pull φ hφ, h.scratch.pull φ hφ,
    h.fall.pull _ (hφ.ext_map _), h.bits.pull φ hφ, h.home.pull _ (hφ.ext_map _), h.name.pull φ hφ, h.comp.pull φ hφ⟩

/-- The windows of the product to which a box is opened at a string. -/
theorem chainWin {s x y} (hs : PTime e s) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => ((κ a).chain (s a)).win (x a) (y a) := by
  have ⟨geo, sys, _, _, _, _, _, _, rename, _, _, _, home, _, _⟩ := h
  have := h.full
  unfold Renaming.win Coding.chain
  ptime

/-- The windows of the product in which the first copy merges the unknown terms of a name. -/
theorem mid : PTime e fun a => (κ a).mid := by
  have ⟨geo, sys, _, _, _, _, sort, _, _, scratch, _, _, _, name, _⟩ := h
  have := h.full
  unfold Coding.mid
  ptime

/-- The products that the opening makes of the unknown terms form a computable family. -/
theorem debts : UPairs e fun a => (g a).debts.pairs (κ a).opening := by
  have := h.geo
  have := h.sys.points
  have := h.bits
  have := h.sort
  have comps : Unif.Listed e fun a => (κ a).opening.Comp := h.full.nodes.prod h.full.nodes
  have pair : PTime (ext e fun a => (g a).Debt) fun p => (κ p.1).opening.pair ((g p.1).debts.cell p.2) p.2 :=
    (h.pull _ ptree_ext).chainWin (by ptime) (UGeo.cell .var) (by ptime)
  exact ⟨h.geo.debts, show PTime e fun a (i : (g a).Debt × Unit × (κ a).opening.Comp) => i.1 by ptime,
    show PTime e fun a (i : (g a).Debt × (κ a).opening.Comp) => i.1 by ptime,
    show PTime e fun a (i : (g a).Debt × Unit × (κ a).opening.Comp) =>
      Geo.debtWin i.1 ∩ (κ a).opening.pair ((g a).debts.cell i.1) i.1 i.2.2 0 by ptime,
    show PTime e fun a (i : (g a).Debt × (κ a).opening.Comp) =>
      (κ a).opening.pair ((g a).debts.cell i.1) i.1 i.2 1 by ptime⟩

/-- The sharing of each sort is computable. -/
theorem listed : UListed (ext e fun a => (κ a).Sr) fun p => (κ p.1).listed p.2 := by
  have := h.geo
  have := h.sort
  have := h.mid
  have := h.full
  -- The products of the input names of one sort form a computable family, to which `UFall.fall` applies.
  have prims : Unif.Listed (ext e fun a => (κ a).Sr) fun p =>
    {u : (g p.1).Prim // (κ p.1).sort ((g p.1).lane (.inr u)) = p.2} := by ptime
  have org : PTime (ext e fun a => (κ a).Sr) fun p (i : {i : (g p.1).Prim × (κ p.1).full.Node × (κ p.1).full.Node //
      (κ p.1).sort ((g p.1).lane (.inr i.1)) = p.2}) =>
      (⟨_, i.2⟩ : {u : (g p.1).Prim // (κ p.1).sort ((g p.1).lane (.inr u)) = p.2}) :=
    .lam (by ptime) (PTree.fst PTime.var)
  have win (z) : PTime (ext e fun a => (κ a).Sr) fun p (i : {i : (g p.1).Prim × (κ p.1).full.Node ×
      (κ p.1).full.Node // (κ p.1).sort ((g p.1).lane (.inr i.1)) = p.2}) => (κ p.1).mid (.inr i.1.1) i.1.2 z := by
    ptime
  have comp := h.comp.pull _ (ptree_ext (ι := fun a => (κ a).Sr))
  exact h.fall.fall (h.stages.imp fun _ eq p => eq p.1) ⟨prims, org, org, win 0, win 1⟩ comp.subtype comp.subtype
    (.const _) (.lam prims (.const ()))

variable (points : PBound e fun a => 2 ^ Fintype.card (X a))
include points

/-- The aggregates of the opening (G1). -/
theorem opening : USpaces e fun a => (κ a).opening.space := by
  have := h.geo
  have := h.sort
  have cells : Unif.Listed (ext e fun a => (κ a).Sr) fun p => {x // (κ p.1).sort ((g p.1).cellLane x) = p.2} := by
    ptime
  have each : USpaces (ext e fun a => (κ a).Sr) fun p => (((κ p.1).chain p.2).opening (κ p.1).bits).space :=
    uSpaces_opening (h.sys.points.pull _ ptree_ext) (points.pull _ ptree_ext) _ _ (h.full.pull _ ptree_ext)
      (h.steps.pull _ ptree_ext) (.const _) (.lam cells (.const ()))
      (((h.pull _ ptree_ext).pull _ ptree_ext).chainWin PTime.var.weaken PTime.var.fst PTime.var.snd)
  refine (USpaces.sigma (δ := fun a s => (((κ a).chain s).opening (κ a).bits).L)
    (V := fun a s => (((κ a).chain s).opening (κ a).bits).space) h.sorts each).congr fun a l => ?_
  exact Open.space_glue _ (fun s => ((κ a).chain s).opening (κ a).bits) (fun _ => .refl _) l

/-- The aggregates of the first copy (G2). -/
theorem norm : USpaces e fun a => (κ a).norm.copy.space :=
  h.debts.copy h.sys.points points _ h.classes h.cls

/-- The aggregates of the edge copy (G3). -/
theorem second : USpaces e fun a => (κ a).second.copy.space := by
  have := h.geo
  have := h.sort
  have := h.mid
  have pairs : UPairs e fun a => .ofComps (g a).Pair _ fun v => (κ a).mid (.inl v) :=
    uPairs_ofComps (by ptime) (h.full.nodes.prod h.full.nodes) (by ptime)
  exact pairs.copy h.sys.points points _ h.sorts
    (show PTime e fun a (v : (g a).Pair) => (κ a).sort ((g a).lane (.inl v)) by ptime)

/-- The aggregates of the sharing (G4). -/
theorem share : USpaces e fun a => (κ a).share.space :=
  .sigma (V := fun a s => ((κ a).listed s).space) h.sorts ⟨_, h.listed.letters,
    (h.listed.pull _ ptree_ext).space_fall ((h.sys.points.pull _ ptree_ext).pull _ ptree_ext)
      ((points.pull _ ptree_ext).pull _ ptree_ext) .var⟩

/-- The aggregates of the side copy (G5). -/
theorem third : USpaces e fun a => (κ a).third.copy.space := by
  let _ (a) : Coded (κ a).share.J := (inferInstance : Coded (Σ s, ((κ a).listed s).J))
  have prods : Unif.Listed e fun a => (κ a).share.J := h.sorts.sigma h.listed.prods
  have each := h.listed.pull (fun p : Σ a, (κ a).share.J => ⟨p.1, p.2.1⟩) (ptree_ext.node (PTime.sigmaFst .var))
  have idx : PTime (ext e fun a => (κ a).share.J) fun p => p.2.2 := PTree.self.snd.snd
  have win (z) : PTime e fun a j => (κ a).share.win j z :=
    .lam prods ((each.win.app _ _ idx).app _ _ (.const z))
  have kind := each.kind.app _ _ idx
  have sides : UPairs e fun a => (κ a).share.sides := ⟨prods, .lam prods .var, .lam prods .var, win 0, win 1⟩
  have := h.sorts
  have b : PTime e fun a => (κ a).b := h.stages.elim fun b eq => (PTime.const b).congr eq
  exact sides.copy h.sys.points points _ (by ptime) (.lam prods (.pair (PTime.sigmaFst .var)
    (.pair (.dite (.ltNat kind.fst b.weaken) (PTime.some kind.fst.restrict) .none) kind.snd.fst)))

/-- The aggregates of the posts under the link tables. -/
theorem posts : USpaces e fun a l => ⨆ (r) (_ : (κ a).setting.pLetter r = l), Bl ((g a).pWin r) := by
  have := h.geo
  exact .classes h.sys.points points (by ptime) h.geo.pRoots (by unfold Setting.pLetter; ptime) (by ptime)

/-- All aggregates of the noise factors can be listed, and generators of their spaces computed, in polynomial time. -/
theorem seedSpace : USpaces e fun a => (κ a).setting.seedSpace :=
  (h.opening points).sum <| (h.norm points).sum <| (h.second points).sum <| (h.share points).sum <|
    (h.third points).sum (h.posts points)

end UCoding

end Time

end Pke.IndependentFactors
