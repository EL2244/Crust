import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.QuadraticGenerator.SettingAndInclusions

/-! # The reduction for the primed factors: indices and windows

This folder is Section 25. For each noise factor l the reduction must output a table that equals t_l + Σ f_h q_{l,e} +
f_g p_l + c_{v₀} ζ_l at the common zeros of the aggregates, without knowing the hidden bits c. It cancels the unknown
terms by planting tables in f_h and q_{l,e}. The two results are `Print.identity` (Theorem 25.17) and `Print.hides`
(Theorem 25.18).

Both are proved for abstract windows. `Geo` has the index sets and windows of Definitions 25.5 and 25.7, `Setting` adds
the five gadgets of Construction 25.10, and `Setting.Good` lists the inclusions that the proofs use.

In this folder a lane is a noise factor, a leg is a cofactor index, a root is a sink and a core is a node pair. `Pair`
is an edge name, `Prim` an input name, `Cell` a box, `PRoot` a link, `Debt` an unknown term and `Letter` an
aggregate. -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Classical

/-- The index sets, windows and spaces of Section 25, with nothing said about where they come from. The index sets are
the noise factors `Ln`, frames `G`, positions `V`, cofactor indices `Leg`, factor contents `Cont`, sites `Site` with
their edges `Ed`, sinks `Root` and node pairs `Core`. `Data.geo` makes them from a noise design. -/
structure Geo (X : Type) : Type 1 where
  (Ln G V Leg Cont Site Ed Root Core : Type)
  [finLn : Fintype Ln] [finG : Fintype G] [finV : Fintype V] [finLeg : Fintype Leg] [finCont : Fintype Cont]
  [finSite : Fintype Site] [finEd : Fintype Ed] [finRoot : Fintype Root] [finCore : Fintype Core]
  /-- The frame g(l) of a noise factor. -/
  frame : Ln → G
  /-- The helper h(l, e), where `false` is the input mode and `true` the edge mode. -/
  helper : Ln → Bool → G
  /-- The noise factor of a cofactor index. -/
  legLane : Leg → Ln
  /-- The noise factor of a factor content. -/
  contLane : Cont → Ln
  /-- The window of a cofactor index, that is, of one summand of p_l. -/
  legWin : Leg → Finset X
  /-- The set D of a factor content, which is the window of one summand of the shift. -/
  contWin : Cont → Finset X
  /-- The position of the hidden bit that multiplies the shift. -/
  v₀ : V
  /-- The factor content of a site. -/
  cont : Site → Cont
  /-- The window of a site, to which its value and the coefficients of its edges are blind. -/
  tagWin : Site → Finset X
  rank : Site → ℕ
  /-- The position of the hidden bit that an edge reads, if it reads one. -/
  scal : Site → Ed → Option V
  /-- The site at the tail of an edge, unless the tail is empty. -/
  next : Site → Ed → Option Site
  /-- The windows w₀ and w₁ of a name and a node pair. -/
  hwin : Site × Ed ⊕ Cont × V → Core → Bool → Finset X
  /-- The frame g to whose table f_g a sink is added. -/
  rootFrame : Root → G
  /-- The site whose value is a sink, for its product with a summand of p_l. -/
  siteRoot : ∀ ρ d, rootFrame ρ = frame (legLane d) → Site
  /-- The site whose value is a selected candidate on side 0, for its product with a summand of p_l. -/
  siteLeg : ∀ (u : Cont × V) (_ : Core) d, helper (contLane u.1) false = frame (legLane d) → Site
  /-- The site whose value is a selected candidate, for its product with the mask on the other side. -/
  siteHalf : Cont × V → Core → Bool → Site
  /-- The factor content for the product of the link table of an edge name with a summand of p_l. -/
  optCont : ∀ (v : Site × Ed) (_ : Core) d, helper (contLane (cont v.1)) true = frame (legLane d) → Cont
  /-- The space of what the first component adds to f_g, and the base space of t_l. -/
  (S : Keys.Sub X) (B : Ln → Keys.Sub X)
  /-- The parts of the spaces of H_g and q_{l,e} that belong to unassigned helper names. -/
  (H₀ : G → Keys.Sub X) (Q₀ : Ln → Bool → Keys.Sub X)

attribute [instance] Geo.finLn Geo.finG Geo.finV Geo.finLeg Geo.finCont Geo.finSite Geo.finEd Geo.finRoot Geo.finCore

namespace Geo
variable {X : Type} (g : Geo X)

/-- The edge names (Definition 25.5(ii)): a site and one of its edges. -/
abbrev Pair : Type := g.Site × g.Ed

/-- The input names (Definition 25.2): a factor content and the position of a hidden bit. -/
abbrev Prim : Type := g.Cont × g.V

/-- A name is a place in a product f_h q_{l,e} where two tables are planted, under masks of its own. -/
abbrev Name : Type := g.Pair ⊕ g.Prim

/-- The boxes (Definition 25.5(iv)). Each indexes one summand of a table that will be opened: of p_l, of the shift ζ_l,
or of one of the two masks of a name. -/
abbrev Cell : Type := g.Leg ⊕ g.Cont ⊕ g.Name × g.Core × Bool

/-- The links (Definition 25.5(v)). They index the tables that are planted in H_h, which the first component supplies,
since it has to open them again. An input name has a set of links for each value of its hidden bit. -/
abbrev PRoot : Type := g.Pair × g.Core ⊕ g.Prim × g.Core × F2

/-- The noise factor of a name. -/
def lane : g.Name → g.Ln := Sum.elim (fun v => g.contLane (g.cont v.1)) fun u => g.contLane u.1

/-- The mode of a name: `true` for an edge name and `false` for an input name. -/
def kind : g.Name → Bool := Sum.isLeft

/-- The helper h(n) of a name, the frame in whose table its side 0 is planted. -/
def nameFrame (n : g.Name) : g.G := g.helper (g.lane n) (g.kind n)

/-- The window of a box. -/
def cellWin : g.Cell → Finset X := Sum.elim g.legWin (Sum.elim g.contWin fun x => g.hwin x.1 x.2.1 x.2.2)

/-- The window of a link table, which is the window w₀ of its name and node pair. -/
def pWin : g.PRoot → Finset X := Sum.elim (fun x => g.hwin (.inl x.1) x.2 false) fun x => g.hwin (.inr x.1) x.2.1 false

/-- Rows (I) to (IV) of Definition 25.7, in this order: the value of a stack times the value of a box. Expanding the
stack along its edges turns each of them into unknown terms at edge names. -/
inductive VDebt : Type
  /-- (I): a sink times a summand of p_l. -/
  | root (ρ : g.Root) (d : g.Leg) (h : g.rootFrame ρ = g.frame (g.legLane d))
  /-- (II): a candidate that is planted in H_h, times a summand of p_l. -/
  | leg (u : g.Prim) (lam : g.Core) (d : g.Leg) (h : g.helper (g.contLane u.1) false = g.frame (g.legLane d))
  /-- (III): a planted candidate times the mask on the other side. -/
  | half (u : g.Prim) (lam lam' : g.Core) (a : Bool)
  /-- (IV): the table planted on side 1 of an edge name, times the mask on side 0. -/
  | tail (v : g.Pair) (lam lam' : g.Core) (σ : g.Site) (h : g.next v.1 v.2 = some σ)

/-- Rows (V) to (VII) of Definition 25.7, in this order: the unknown terms at inputs, in which a hidden bit multiplies
the value of a box. -/
inductive IDebt : Type
  /-- (V): the table planted on side 0 of an edge name, times the mask on side 1. -/
  | mask (v : g.Pair) (lam lam' : g.Core) (i : g.V) (h : g.scal v.1 v.2 = some i)
  /-- (VI): the same table times a summand of p_l. -/
  | leg (v : g.Pair) (lam : g.Core) (d : g.Leg) (i : g.V) (h : g.scal v.1 v.2 = some i)
      (h' : g.helper (g.contLane (g.cont v.1)) true = g.frame (g.legLane d))
  /-- (VII): the hidden bit at `v₀` times a summand of the shift. -/
  | shift (c : g.Cont)

/-- The unknown terms (Definition 25.7). Each is the product of the value of a box, a known table, and an unknown factor
that depends only on its name. -/
abbrev Debt : Type := g.VDebt × g.Ed ⊕ g.IDebt

variable {g}

/-- The site whose value is unknown in the term. -/
def VDebt.site : g.VDebt → g.Site
  | .root ρ d h => g.siteRoot ρ d h
  | .leg u lam d h => g.siteLeg u lam d h
  | .half u lam _ a => g.siteHalf u lam a
  | .tail _ _ _ σ _ => σ

/-- The box that an unknown term at a stack opens. -/
def VDebt.cell : g.VDebt → g.Cell
  | .root _ d _ => .inl d
  | .leg _ _ d _ => .inl d
  | .half u _ lam' a => .inr (.inr (.inr u, lam', !a))
  | .tail v _ lam' _ _ => .inr (.inr (.inl v, lam', false))

/-- The input name at which an unknown term at an input is cancelled. -/
def IDebt.prim : g.IDebt → g.Prim
  | .mask v _ _ i _ => (g.cont v.1, i)
  | .leg v lam d i _ h => (g.optCont v lam d h, i)
  | .shift c => (c, g.v₀)

/-- The box that an unknown term at an input opens. -/
def IDebt.cell : g.IDebt → g.Cell
  | .mask v _ lam' _ _ => .inr (.inr (.inl v, lam', true))
  | .leg _ _ d _ _ _ => .inl d
  | .shift c => .inr (.inl c)

instance : Finite g.VDebt := by
  let f : g.VDebt → g.Root × g.Leg ⊕ g.Prim × g.Core × g.Leg ⊕ g.Prim × g.Core × g.Core × Bool ⊕
      g.Pair × g.Core × g.Core × g.Site
    | .root ρ d _ => .inl (ρ, d)
    | .leg u l d _ => .inr (.inl (u, l, d))
    | .half u l l' a => .inr (.inr (.inl (u, l, l', a)))
    | .tail v l l' σ _ => .inr (.inr (.inr (v, l, l', σ)))
  refine .of_injective f fun x y h => ?_
  cases x <;> cases y <;> simp_all [f]

instance : Finite g.IDebt := by
  let f : g.IDebt → g.Pair × g.Core × g.Core × g.V ⊕ g.Pair × g.Core × g.Leg × g.V ⊕ g.Cont
    | .mask v l l' i _ => .inl (v, l, l', i)
    | .leg v l d i _ _ => .inr (.inl (v, l, d, i))
    | .shift c => .inr (.inr c)
  refine .of_injective f fun x y h => ?_
  cases x <;> cases y <;> simp_all [f]

noncomputable instance : Fintype g.VDebt := .ofFinite _
noncomputable instance : Fintype g.IDebt := .ofFinite _

/-- The name at which an unknown term is cancelled. -/
def target : g.Debt → g.Name := Sum.map (fun x => (x.1.site, x.2)) IDebt.prim

variable [Fintype X] [DecidableEq X]

/-- The window of the known table of an unknown term. -/
def debtWin : g.Debt → Finset X
  | .inl (.tail v lam _ σ _, _) => g.hwin (.inl v) lam true ∩ g.tagWin σ
  | .inl (x, _) => g.tagWin x.site
  | .inr (.mask v lam ..) => g.hwin (.inl v) lam false
  | .inr (.leg v lam ..) => g.hwin (.inl v) lam false
  | .inr (.shift _) => Finset.univ

variable (g)

/-- The window of the unknown factor of a name. At an input that factor is a bit, which is blind to everything. -/
def unknownFactorWin : g.Name → Finset X := Sum.elim (fun v => g.tagWin v.1) fun _ => Finset.univ

/-- The unknown terms as a family in the sense of Definition 21.5. Each opens its box at itself, not at its name, and
its known table has a single component. -/
@[reducible] noncomputable def debts : Debts X g.Cell g.Debt where
  Debt := g.Debt
  Be := Unit
  cell := Sum.elim (fun x => x.1.cell) IDebt.cell
  name := id
  win d _ := debtWin d

end Geo

/-- The five gadgets of Construction 25.10, with abstract windows. The boxes are opened (`opening`, G1), and the unknown
terms of each name are copied to one product of middle factors (`norm`, G2). At an edge name that product is copied to
the windows of the name (`second`, G3). At an input name it is shared (`share`, G4), and each side is copied (`third`,
G5). -/
structure Setting (X : Type) [Fintype X] [DecidableEq X] : Type 1 extends Geo X where
  opening : Open X toGeo.Cell toGeo.Debt
  norm : Copy (toGeo.debts.pairs opening)
  /-- The windows of the middle factors of a name. -/
  mid : toGeo.Name → norm.Comp → Fin 2 → Finset X
  second : Copy (.ofComps toGeo.Pair norm.Comp fun v => mid (.inl v))
  share : Share (.ofComps toGeo.Prim norm.Comp fun u => mid (.inr u))
  third : Copy share.sides
  /-- The components of the new factors of (G3) are indexed by the node pairs. -/
  secondComp : Core ≃ second.Comp
  /-- So are those of (G5). -/
  thirdComp : Core ≃ third.Comp

namespace Setting
variable {X : Type} [Fintype X] [DecidableEq X] (T : Setting X)

/-- The aggregates (Definition 25.12(i)): those of the five gadgets, and last the link aggregates. -/
abbrev Letter : Type := T.opening.L ⊕ T.norm.L ⊕ T.second.L ⊕ T.share.L ⊕ T.third.L ⊕ T.G × Option F2

/-- The link aggregate to which a link posts. Each helper has one for edge names, and one for each side of the input
names. -/
def pLetter : T.PRoot → T.G × Option F2 :=
  Sum.elim (fun x => (T.nameFrame (.inl x.1), none)) fun x => (T.nameFrame (.inr x.1), some x.2.2)

/-- The space of an aggregate. -/
def seedSpace : T.Letter → Keys.Sub X :=
  Sum.elim T.opening.space <| Sum.elim T.norm.space <| Sum.elim T.second.space <| Sum.elim T.share.space <|
    Sum.elim T.third.space fun l => ⨆ (r) (_ : T.pLetter r = l), Bl (T.pWin r)

/-- The revealed tables (Definition 25.12(iv)): the aggregates, p_l, ζ_l, H_g and q_{l,e}, in this order. -/
abbrev Shown : Type := T.Letter ⊕ T.Ln ⊕ T.Ln ⊕ T.G ⊕ T.Ln × Bool

/-- The space in which a revealed table should look uniform. -/
def space : T.Shown → Keys.Sub X
  | .inl l => T.seedSpace l
  | .inr (.inl l) => ⨆ (d) (_ : T.legLane d = l), Bl (T.legWin d)
  | .inr (.inr (.inl l)) => ⨆ (c) (_ : T.contLane c = l), Bl (T.contWin c)
  | .inr (.inr (.inr (.inl g))) => T.H₀ g ⊔ ⨆ (n) (_ : T.nameFrame n = g) (lam), Bl (T.hwin n lam false)
  | .inr (.inr (.inr (.inr (l, e)))) =>
    T.Q₀ l e ⊔ ⨆ (n) (_ : T.lane n = l ∧ T.kind n = e) (lam), Bl (T.hwin n lam true)

/-- The input name and the side of a share. The copy (G5) merges the shares on which these agree. -/
def side (j : T.share.J) : T.Prim × F2 := (T.share.org j, T.share.side j)

/-- A side, as an element of `Fin 2`. -/
def ix (a : Bool) : Fin 2 := bif a then 1 else 0

/-- All that the identity and the hybrids need to know about the windows. Tails keep the content and lower the rank, the
new factors of the copies fit the windows of the names, and the base space of a noise factor absorbs the remainders of
the gadgets (Proposition 25.15) and the products of tables with different names (Lemma 25.6(d), (e)). -/
structure Good : Prop where
  -- tails
  next_cont : ∀ σ e σ', T.next σ e = some σ' → T.cont σ' = T.cont σ
  next_win : ∀ σ e σ', T.next σ e = some σ' → T.tagWin σ ⊆ T.tagWin σ'
  next_rank : ∀ σ e σ', T.next σ e = some σ' → T.rank σ' < T.rank σ
  -- an unknown term is cancelled in the noise factor in which it arises
  lane_root : ∀ ρ d h, T.contLane (T.cont (T.siteRoot ρ d h)) = T.legLane d
  lane_leg : ∀ u lam d h, T.contLane (T.cont (T.siteLeg u lam d h)) = T.legLane d
  lane_half : ∀ u lam a, T.contLane (T.cont (T.siteHalf u lam a)) = T.contLane u.1
  lane_opt : ∀ v lam d h, T.contLane (T.optCont v lam d h) = T.legLane d
  -- the windows of the sites, boxes and new factors fit those of the names
  hwin_tag : ∀ v lam, T.hwin (.inl v) lam true ⊆ T.tagWin v.1
  cell : ∀ κ, T.opening.D κ = T.cellWin κ
  mid : ∀ d c a, T.mid (Geo.target d) c a ⊆ T.norm.out d c a
  second : ∀ v lam a, T.hwin (.inl v) lam a ⊆ T.second.out v (T.secondComp lam) (ix a)
  third : ∀ j lam a, T.hwin (.inr (T.share.org j)) lam a ⊆ T.third.out j (T.thirdComp lam) (ix a)
  -- the remainders and cross terms of the gadgets are absorbed (Proposition 25.15)
  open_rest : ∀ d, Bl (T.unknownFactorWin (Geo.target d)) * (T.debts.space d * T.opening.rest (T.debts.cell d) d) ≤
    T.B (T.lane (Geo.target d))
  norm_rest : ∀ d, Bl (T.unknownFactorWin (Geo.target d)) * T.norm.rest d ≤ T.B (T.lane (Geo.target d))
  norm_cross : ∀ n, Bl (T.unknownFactorWin n) * T.norm.cross Geo.target n ≤ T.B (T.lane n)
  second_rest : ∀ v, Bl (T.tagWin v.1) * T.second.rest v ≤ T.B (T.lane (.inl v))
  share_rest : ∀ u, T.share.rest u ≤ T.B (T.lane (.inr u))
  third_rest : ∀ j, T.third.rest j ≤ T.B (T.lane (.inr (T.share.org j)))
  third_cross : ∀ t, T.third.cross T.side t ≤ T.B (T.lane (.inr t.1))
  -- so are all products in f_h q_{l,e} but those at one name and those of two unassigned parts (Lemma 25.6(d), (e))
  cross : ∀ n n' lam lam', n ≠ n' → T.nameFrame n' = T.nameFrame n →
    Bl (T.hwin n' lam' false ∩ T.hwin n lam true) ≤ T.B (T.lane n)
  S_cell : ∀ n lam, T.S * Bl (T.hwin n lam true) ≤ T.B (T.lane n)
  S_idle : ∀ l e, T.S * T.Q₀ l e ≤ T.B l
  idle_cell : ∀ n lam, T.H₀ (T.nameFrame n) * Bl (T.hwin n lam true) ≤ T.B (T.lane n)
  cell_idle : ∀ n lam l e, T.nameFrame n = T.helper l e → Bl (T.hwin n lam false) * T.Q₀ l e ≤ T.B l

/-- A bound on the numbers of keys, posts and revealed tables. It is the factor that the hybrids lose. -/
noncomputable def count : ℕ :=
  Fintype.card T.Cell + Fintype.card T.Debt + Fintype.card T.PRoot + Fintype.card T.Name + Fintype.card T.share.J +
    Fintype.card T.Shown + Fintype.card (Σ κ, T.opening.Post κ) + Fintype.card (Σ d, T.norm.Post d) +
    Fintype.card (Σ v, T.second.Post v) + Fintype.card (Σ j, T.third.Post j) + 1

end Setting

end Pke.IndependentFactors.Lane
