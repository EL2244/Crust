import ThreeXors.IndependentFactors.CopyAndOpen.CombiningOpeningsAndSharings
import ThreeXors.IndependentFactors.Share.IntersectionsInAllRounds
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ErrorTermsAndInclusions

/-! # The five gadgets

Construction 25.10, for abstract index sets. A choice of codes, targets and names over a set system (`Coding`) defines
the opening, the three copies and the sharing, which form `Coding.setting`. `Coding.Good` states the conditions on this
choice, and `Geo.Good` the inclusions that involve no gadget. `RemaindersInBaseSpaces` shows that the two together give
`Setting.Good`. -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X]

/-- The chunk strings, which have one chunk for each region and serve as names in a region code. -/
abbrev Wd (C : Codes) : Type := C.Area → C.Chunk

/-- The noise factor of a box. -/
def Geo.cellLane (g : Geo X) : g.Cell → g.Ln := Sum.elim g.legLane (Sum.elim g.contLane fun x => g.lane x.1)

/-- The set D_n of a name, which is the window of its factor content. The gadgets keep it inside all their windows. -/
def Geo.carrier (g : Geo X) (n : g.Name) : Finset X := g.contWin (n.elim (fun v => g.cont v.1) Prod.fst)

/-- Factor tools and a factor naming (Definition 25.9), with sorts `Sr` and classes `Cl` of unknown terms. Each sort has
two codes for the opening (`rename`), one for the first copy (`scratch`) and descent data for the sharing (`fall`). The
fields from `bits` to `comp` are the names, and the last two are Lemma 25.8. -/
structure Coding (g : Geo X) (σ : System Nd C X) : Type 1 where
  (Sr Cl J : Type)
  [finSr : Fintype Sr] [finCl : Fintype Cl] [finJ : Fintype J]
  /-- The length of the keys of the pads, the length of the bit strings of the unknown terms, the number of stages of
  the sharing, and the length of the words `comp`. -/
  (lam m b l : ℕ)
  sort : g.Ln → Sr
  cls : g.Debt → Cl
  rename : Sr → Bool → Code C
  scratch : Sr → Code C
  fall : Sr → Fall σ
  /-- The target of a helper, whose primary names are the names. -/
  target : g.G → Target X g.Name (Wd C)
  /-- The node pairs are pairs of indices of the truncated mask system. -/
  core : g.Core ≃ (σ.padTree J σ.mid lam).Node × (σ.padTree J σ.mid lam).Node
  /-- The bit string along which an unknown term opens its box. -/
  bits : g.Debt → Word m
  /-- The primary name of a box and a bit string in the opening. -/
  home : g.Cell → Word m → Wd C
  /-- The pad names. -/
  node : (Nd × J) × (Nd × J) × (Nd × J) → Wd C
  /-- The chunk string of a name: its primary name in (G2) and its origin name in (G3). -/
  name : g.Name → Wd C
  /-- The origin name of an unknown term in (G2). -/
  debt : g.Debt → Wd C
  /-- The origin name in the opening. -/
  blank : Wd C
  /-- Words for the components of the products that are shared. -/
  comp : Naming (g.Prim × (σ.padTree J σ.last lam).Node × (σ.padTree J σ.last lam).Node) C.Chunk l
  debt_win : ∀ d, g.carrier (Geo.target d) ⊆ Geo.debtWin d
  debt_cell : ∀ d, g.carrier (Geo.target d) ⊆ g.cellWin (g.debts.cell d)

attribute [instance] Coding.finSr Coding.finCl Coding.finJ

namespace Coding
variable {g : Geo X} {σ : System Nd C X} (κ : Coding g σ)

/-- The mask system Tr_{d₂}(J), on the whole tree. -/
noncomputable abbrev full : PadTree X := σ.padTree κ.J σ.last κ.lam

/-- The mask system Tr_{d₁}(J), on the truncated tree, whose nodes all contain the lower zone. -/
noncomputable abbrev upper : PadTree X := σ.padTree κ.J σ.mid κ.lam

/-- The node and the element of `J` of an index of a pad, whatever the depth of the tree. -/
def forget {e : ℕ} (y : (σ.padTree κ.J e κ.lam).Node) : Nd × κ.J := (y.1.1, y.2)

/-- The pad name of the index `y`, in the pad that belongs to the component `c`. -/
def padName {e : ℕ} (c : κ.full.Node × κ.full.Node) (y : (σ.padTree κ.J e κ.lam).Node) : Wd C :=
  κ.node (κ.forget c.1, κ.forget c.2, κ.forget y)

/-- The opening along strings (Definition 21.12) of the boxes of one sort. -/
noncomputable def chain (s : κ.Sr) :
    Renaming κ.full {x // κ.sort (g.cellLane x) = s} κ.m Unit (Wd C) (Wd C) where
  D x := g.cellWin x
  kind _ := ()
  code b := (κ.rename s b).target σ
  home x := κ.home x
  name := κ.padName
  org := κ.blank

/-- The gadget (G1), which opens the boxes at the unknown terms: the disjoint union of the openings of the sorts. -/
noncomputable def opening : Open X g.Cell g.Debt :=
  .glue (fun x => κ.sort (g.cellLane x)) (fun s => (κ.chain s).opening κ.bits) fun _ => .refl _

/-- The plan of the first copy (G2), which takes all unknown terms of a name to one primary name in the code
`scratch`. -/
noncomputable def norm : Plan (g.debts.pairs κ.opening) κ.full κ.Cl (Wd C) (Wd C) where
  cls := κ.cls
  D d := g.carrier (Geo.target d)
  D_left i := Finset.subset_inter (κ.debt_win _) ((κ.debt_cell _).trans Finset.subset_union_left)
  D_right j := (κ.debt_cell _).trans Finset.subset_union_left
  target d := (κ.scratch (κ.sort (g.lane (Geo.target d)))).target σ
  ta d := κ.name (Geo.target d)
  org := κ.debt
  nameA i := κ.padName i.2.2
  nameB j := κ.padName j.2

/-- The windows of the middle factors of a name. -/
noncomputable def mid (n : g.Name) : κ.full.Node × κ.full.Node → Fin 2 → Finset X :=
  pairWin κ.full (g.carrier n) (((κ.scratch (κ.sort (g.lane n))).target σ).side (κ.name n))

/-- The plan of the edge copy (G3), from the middle factors of an edge name to the target of its helper. -/
noncomputable def second : Plan (.ofComps g.Pair (κ.full.Node × κ.full.Node) fun v => κ.mid (.inl v)) κ.upper κ.Sr
    g.Name (Wd C) where
  cls v := κ.sort (g.lane (.inl v))
  D v := g.carrier (.inl v)
  D_left _ := Finset.subset_union_left
  D_right _ := Finset.subset_union_left
  target v := κ.target (g.nameFrame (.inl v))
  ta := .inl
  org v := κ.name (.inl v)
  nameA i := κ.padName i.2
  nameB j := κ.padName j.2

/-- The products of the middle factors of the input names, which are to be shared. -/
@[reducible] noncomputable def prims : Pairs X :=
  .ofComps g.Prim (κ.full.Node × κ.full.Node) fun u => κ.mid (.inr u)

/-- The sharing of the input names of one sort, with `b` stages. -/
noncomputable def listed (s : κ.Sr) : Listed (κ.prims.restrict (fun u => κ.sort (g.lane (.inr u))) s) Unit C.Chunk
    ((κ.fall s).width κ.b κ.l) :=
  (κ.fall s).fall κ.b ⟨κ.comp.subtype _, κ.comp.subtype _⟩ fun _ => ()

/-- The gadget (G4): the disjoint union of the sharings of the sorts. -/
noncomputable def share : Share κ.prims := .glue _ fun s => (κ.listed s).toShare

/-- The windows of a share contain the set D of its input name. -/
theorem carrier_subset_share (j : κ.share.J) (a) : g.carrier (.inr (κ.share.org j)) ⊆ κ.share.win j a :=
  (κ.fall j.1).subset_win_fall (P := κ.prims.restrict (fun u => κ.sort (g.lane (.inr u))) j.1) _ _
    (fun u => g.carrier (.inr u.1)) (fun _ => Finset.subset_union_left) (fun _ => Finset.subset_union_left) j.2 a

/-- The plan of the side copy (G5), from the shares to the target of the helper of their input name. The class of a
share is its sort, stage and type. -/
noncomputable def third : Plan κ.share.sides κ.upper (κ.Sr × Option (Fin κ.b) × Fin 3) g.Name (Wd C) where
  cls j := (j.1, if h : ((κ.listed j.1).kind j.2).1 < κ.b then some ⟨_, h⟩ else none, ((κ.listed j.1).kind j.2).2.1)
  D j := g.carrier (.inr (κ.share.org j))
  D_left j := κ.carrier_subset_share j 0
  D_right j := κ.carrier_subset_share j 1
  target j := κ.target (g.nameFrame (.inr (κ.share.org j)))
  ta j := .inr (κ.share.org j)
  org j := (κ.listed j.1).nameJ.toName (κ.fall j.1).area ((κ.fall j.1).tag false) j.2
  nameA _ y := κ.node (κ.forget y, κ.forget y, κ.forget y)
  nameB _ y := κ.node (κ.forget y, κ.forget y, κ.forget y)

/-- The five gadgets together. -/
@[reducible] noncomputable def setting : Setting X where
  toGeo := g
  opening := κ.opening
  norm := κ.norm.copy
  mid := κ.mid
  second := κ.second.copy
  share := κ.share
  third := κ.third.copy
  secondComp := κ.core
  thirdComp := κ.core

/-- The pool Own(s) of a sort: the literals of its three codes and of its descent data. -/
def Own (s : κ.Sr) (l : Lit Nd C) : Prop :=
  (κ.rename s false).Own l ∨ (κ.rename s true).Own l ∨ (κ.scratch s).Own l ∨ (κ.fall s).OwnBelow κ.b l

/-- The conditions on a coding, where `own h` is the pool of the upper code of the helper `h`. The pools do not conflict
and the names are injective (Definition 25.9), the targets of the helpers are large and cover the windows of the names
(Lemma 25.6(b), (c)), and large windows are absorbed (`base_name` and `base_debt`, forms of Lemma 25.14(a) and (b)). -/
structure Good (own : g.G → Lit Nd C → Prop) : Prop where
  -- the pools do not conflict
  apart_rename : ∀ s, Apart (Nd := Nd) (κ.rename s false).Own (κ.rename s true).Own
  apart_scratch : ∀ s b, Apart (Nd := Nd) (κ.scratch s).Own (κ.rename s b).Own
  apart_fall : ∀ s, Apart ((κ.fall s).OwnBelow κ.b) (κ.scratch s).Own
  apart_target : ∀ n, Apart (own (g.nameFrame n)) (κ.Own (κ.sort (g.lane n)))
  -- the descent data are as the sharing needs them
  top : ∀ s, (κ.fall s).Λ.B = κ.b + 1
  distinct : ∀ s, (κ.fall s).Distinct κ.b
  short : ∀ s, (κ.fall s).width κ.b κ.l ≤ (κ.fall s).k
  -- the names are injective
  bits : κ.bits.Injective
  home : κ.home.uncurry.Injective
  node : κ.node.Injective
  name : κ.name.Injective
  debt : κ.debt.Injective
  -- the class of an unknown term determines its sort, and its box has the noise factor of its name
  cls : ∀ d d', κ.cls d = κ.cls d' → κ.sort (g.lane (Geo.target d)) = κ.sort (g.lane (Geo.target d'))
  cell : ∀ d, g.cellLane (g.debts.cell d) = g.lane (Geo.target d)
  -- the targets of the helpers are large in the upper zone, and cover the windows of the names
  target_cell : ∀ h a, Inside σ (own h) 1 (σ.zone .high) ((κ.target h).E a)
  target_pair : ∀ h a x x', x ≠ x' →
    Inside σ (own h) 3 (σ.zone .high) (((κ.target h).E a \ (κ.target h).g a x) ∩ (κ.target h).g a x')
  hwin : ∀ n lam a, g.hwin n lam a ⊆
    pairWin κ.upper (g.carrier n) ((κ.target (g.nameFrame n)).side n) (κ.core lam) (Setting.ix a)
  -- large windows are absorbed
  base_debt : ∀ d d', κ.cls d = κ.cls d' → ∀ W, Inside σ (κ.Own (κ.sort (g.lane (Geo.target d)))) 30 (σ.zone .high) W →
    Bl (g.unknownFactorWin (Geo.target d) ∩ Geo.debtWin d' ∩ W) ≤ g.B (g.lane (Geo.target d))
  base_name : ∀ n W, Inside σ (κ.Own (κ.sort (g.lane n)) ⊔ own (g.nameFrame n)) 30 (σ.zone .high) W →
    Bl (g.unknownFactorWin n ∩ W) ≤ g.B (g.lane n)

end Coding

/-- The conditions of `Setting.Good` that involve no gadget: those on tails and sites, and Lemma 25.6(d) and (e). -/
structure Geo.Good (g : Geo X) : Prop where
  next_cont : ∀ σ e σ', g.next σ e = some σ' → g.cont σ' = g.cont σ
  next_win : ∀ σ e σ', g.next σ e = some σ' → g.tagWin σ ⊆ g.tagWin σ'
  next_rank : ∀ σ e σ', g.next σ e = some σ' → g.rank σ' < g.rank σ
  lane_root : ∀ ρ d h, g.contLane (g.cont (g.siteRoot ρ d h)) = g.legLane d
  lane_leg : ∀ u lam d h, g.contLane (g.cont (g.siteLeg u lam d h)) = g.legLane d
  lane_half : ∀ u lam a, g.contLane (g.cont (g.siteHalf u lam a)) = g.contLane u.1
  lane_opt : ∀ v lam d h, g.contLane (g.optCont v lam d h) = g.legLane d
  hwin_tag : ∀ v lam, g.hwin (.inl v) lam true ⊆ g.tagWin v.1
  cross : ∀ n n' lam lam', n ≠ n' → g.nameFrame n' = g.nameFrame n →
    Bl (g.hwin n' lam' false ∩ g.hwin n lam true) ≤ g.B (g.lane n)
  S_cell : ∀ n lam, g.S * Bl (g.hwin n lam true) ≤ g.B (g.lane n)
  S_idle : ∀ l e, g.S * g.Q₀ l e ≤ g.B l
  idle_cell : ∀ n lam, g.H₀ (g.nameFrame n) * Bl (g.hwin n lam true) ≤ g.B (g.lane n)
  cell_idle : ∀ n lam l e, g.nameFrame n = g.helper l e → Bl (g.hwin n lam false) * g.Q₀ l e ≤ g.B l

end Pke.IndependentFactors.Lane
