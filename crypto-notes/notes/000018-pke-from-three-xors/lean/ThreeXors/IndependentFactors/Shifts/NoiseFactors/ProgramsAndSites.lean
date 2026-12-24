import ThreeXors.Compression.NoiseSpaces.CountingWindowIndices
import ThreeXors.Compression.NoiseSpaces.WindowsOfHelpers
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.BranchingProgramOfStacks
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.ErrorTermsAndInclusions
import ThreeXors.Pads.Tree.TruncatedTree

/-! # Programs, sites and names for a noise design

Definitions 25.2 and 25.5. Factor data (`Data`) give a noise design one branching program for each sink and each
selected candidate. A site is a stack of a program, taken with a factor content and a helper tag whose sets lie in the
window of the program. Each edge of a site, and each pair of a factor content and a position, stands for a helper name
of the design. `Data.geo` presents all this as an instance of the abstract `Geo`. -/

noncomputable section

namespace Pke.IndependentFactors.Lane

open Pke.Keys Noise Classical

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {w : World Nd C X}

/-- The cofactor indices of a noise design. -/
abbrev Legs (N : Sys w) : Type := {d // N.IsLeg d}

/-- The factor contents of a noise design. -/
abbrev Conts (N : Sys w) : Type := {c // N.IsFactorContent c}

instance (N : Sys w) : Finite (Conts N) :=
  let ⟨_, h⟩ := w.exists_small N.L₀
  (h.factorContents (Nat.lt_pow_self h.two_le).le).finite

instance (N : Sys w) : Finite (Legs N) :=
  let ⟨_, h⟩ := w.exists_small N.L₀
  (h.legs (Nat.lt_pow_self h.two_le).le).finite

noncomputable instance (N : Sys w) : Fintype (Legs N) := .ofFinite _
noncomputable instance (N : Sys w) : Fintype (Conts N) := .ofFinite _

/-- The node pairs: two indices of products of a pad, on the tree truncated at the depth d₁ (`mid`). -/
abbrev Cores (w : World Nd C X) (J : Type) : Type := (w.σ.Inner w.σ.mid × J) × w.σ.Inner w.σ.mid × J

/-- The factor core of a node pair: the primary part of the helper and the two nodes. -/
noncomputable def coreAtoms {J : Type} (c : Bool) (h : Helper) (lam : Cores w J) : Finset w.At :=
  {w.ground.primaryLit c h, w.ground.node lam.1.1, w.ground.node lam.2.1}

/-- The helper index that a node pair gives to a helper name. -/
noncomputable def helperIndexOf (N : Sys w) {J : Type} (n : HName w.p Nd C) (lam : Cores w J) : HelperIndex w.p Nd C :=
  ⟨n, coreAtoms N.me (n.helper N.me) lam⟩

omit [Fintype Nd] in
/-- A node pair gives a factor core. -/
theorem isLaneCore_coreAtoms {J : Type} (c : Bool) (h : Helper) (lam : Cores w J) :
    w.ground.IsLaneCore c h (coreAtoms c h lam) :=
  ⟨_, ⟨by simpa using ⟨⟨_, rfl, lam.1.1.2⟩, _, rfl, lam.2.1.2⟩, Finset.card_le_two⟩, Finset.Subset.rfl⟩

omit [Fintype Nd] in
/-- Each factor core lies in that of a node pair: fill it up with the root of the tree. -/
theorem exists_coreAtoms {J : Type} [Nonempty J] (pos : 0 < w.σ.mid) {c : Bool} {h : Helper} {K : Finset w.At}
    (hK : w.ground.IsLaneCore c h K) : ∃ lam : Cores w J, K ⊆ coreAtoms c h lam := by
  obtain ⟨K, ⟨of, card⟩, sub⟩ := hK
  obtain ⟨j⟩ := ‹Nonempty J›
  have key (a b : w.σ.Inner w.σ.mid) (e : K ⊆ {w.ground.node a, w.ground.node b}) :=
    (⟨((a, j), b, j), sub.trans (Finset.insert_subset_insert _ e)⟩ : ∃ lam : Cores w J, _ ⊆ coreAtoms c h lam)
  let r : w.σ.Inner w.σ.mid := ⟨w.σ.root, w.σ.depth_root.trans_lt pos⟩
  obtain e | e | e : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 := by omega
  · exact key r r (Finset.card_eq_zero.1 e ▸ Finset.empty_subset _)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 e
    obtain ⟨ν, rfl, hν⟩ := of a (by simp)
    exact key ⟨ν, hν⟩ r (by simp)
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 e
    obtain ⟨ν, rfl, hν⟩ := of a (by simp)
    obtain ⟨ν', rfl, hν'⟩ := of b (by simp)
    exact key ⟨ν, hν⟩ ⟨ν', hν'⟩ Finset.Subset.rfl

omit [Fintype Nd] in
/-- A helper name of the design and a node pair give a helper index of the design. -/
theorem isHelperIndex_helperIndexOf {N : Sys w} {J : Type} {n : HName w.p Nd C} (h : N.IsHName n) (lam : Cores w J) :
    N.IsHelperIndex (helperIndexOf N n lam) := ⟨h, isLaneCore_coreAtoms ..⟩

/-- The helper name for which an input name stands, where `j` is the number of its position. -/
def inputHelperName (c : LCont w.p Nd C) (j : ℕ) : HName w.p Nd C := ⟨c, .none, false, j⟩

/-- Factor data (Definition 25.2): a wire system `W` with few descendants; sinks `Root`, each with two entries, a frame
and an output grid of the other sheet; numbers `inp` for the positions; and a wire `item` for each selected candidate.
The edge numbering `pa` is included, and `Numbered` has the conditions on it. -/
structure Data (N : Sys w) : Type 1 where
  /-- The positions, the index set of the mask systems, and the sinks. -/
  (V J Root : Type)
  [finV : Fintype V] [finJ : Fintype J] [nonemptyJ : Nonempty J] [finRoot : Fintype Root]
  /-- The truncated tree has a node, so that there are node pairs. -/
  mid_pos : 0 < w.σ.mid
  v₀ : V
  W : Wires X V
  /-- The entries of all programs have level at most `L` and at most `Sz` descendants. -/
  (L Sz : ℕ)
  below : W.Below L Sz
  /-- The two entries of a sink. -/
  head : Root → Head W L
  /-- The frame g to whose table f_g a sink is added. -/
  frame : Root → Frame
  /-- The output grid of a sink, which belongs to the other sheet (`terminal`) and is its window (`head_win`). -/
  out : Root → w.At
  terminal : ∀ ρ, w.ground.Terminal (!N.me) (out ρ)
  head_win : ∀ ρ, (head ρ).win = w.real (out ρ)
  /-- The number that a position has in its helper names. -/
  inp : V → ℕ
  inp_inj : inp.Injective
  inp_lt : ∀ i, inp i < N.nH false
  /-- The wire that carries the selected candidate of an input name, a node pair and a side. -/
  item : Conts N × V → Cores w J → Bool → W.Wire
  item_level : ∀ u lam a, W.level (item u lam a) ≤ L
  item_win : ∀ u lam a, N.helperWindow (helperIndexOf N (inputHelperName u.1.1 (inp u.2)) lam) a ⊆ W.win (item u lam a)
  /-- The number that an edge of a program has in its helper names. -/
  pa : (Root ⊕ (Conts N × V) × Cores w J × Bool) × Option (List W.Wire) × Option W.Ed → ℕ

attribute [instance] Data.finV Data.finJ Data.nonemptyJ Data.finRoot

namespace Data
variable {N : Sys w} (D : Data N)

/-- The programs (Definition 25.3): one for each sink and one for each selected candidate. -/
abbrev Rt : Type := D.Root ⊕ (Conts N × D.V) × Cores w D.J × Bool

/-- The helper index of an input name and a node pair. -/
noncomputable def inputHelperIndex (u : Conts N × D.V) (lam : Cores w D.J) : HelperIndex w.p Nd C :=
  helperIndexOf N (inputHelperName u.1.1 (D.inp u.2)) lam

omit [Fintype Nd] in
/-- An input name stands for a helper name of the design. -/
theorem isHName_inputHelperName (u : Conts N × D.V) : N.IsHName (inputHelperName u.1.1 (D.inp u.2)) :=
  ⟨u.1.2, rfl, D.inp_lt _⟩

omit [Fintype Nd] in
theorem isHelperIndex_inputHelperIndex (u lam) : N.IsHelperIndex (D.inputHelperIndex u lam) :=
  isHelperIndex_helperIndexOf (D.isHName_inputHelperName u) lam

/-- The entries and the window of a program. For a candidate the entries are its wire and 1. -/
noncomputable def heads : D.Rt → Head D.W D.L
  | .inl ρ => D.head ρ
  | .inr (u, lam, a) =>
    { wire := fun z => bif z then none else some (D.item u lam a)
      win := N.helperWindow (D.inputHelperIndex u lam) a
      level := by rintro (_ | _) g ⟨⟩; exact D.item_level ..
      subset := by rintro (_ | _) g ⟨⟩; exact D.item_win .. }

/-- `pa` is an edge numbering (Definition 25.5): the edges of all programs have different numbers, in the range that the
design offers to helper names of the edge mode. -/
structure Numbered : Prop where
  inj : Set.InjOn D.pa {x | (D.heads x.1).IsVertex D.below x.2.1}
  lt : ∀ x, (D.heads x.1).IsVertex D.below x.2.1 → D.pa x < N.nH true

/-- A possible site: a program `ρ`, a list of wires or ⋆ (`x`), a factor content `c` and a helper tag `t`. -/
structure Spot : Type where
  ρ : D.Rt
  x : Option (List D.W.Wire)
  c : Conts N
  t : HTag C w.At

/-- The window of a site: the union of the sets of its factor content and its helper tag. -/
noncomputable def spotWin (σ : D.Spot) : Finset X := N.contentWindow σ.c.1 ∪ N.tagSet σ.c.1.lane true σ.t

/-- Definition 25.5(i): `x` is a stack of the program, the tag belongs to the noise factor of the content, and the
window lies in the window of the program. -/
structure IsSite (σ : D.Spot) : Prop where
  vertex : (D.heads σ.ρ).IsVertex D.below σ.x
  tag : N.IsFactorTag σ.c.1.lane σ.t
  subset : D.spotWin σ ⊆ (D.heads σ.ρ).win

/-- The sites. A stack is taken once for each factor content and helper tag that fit its program. -/
abbrev Site : Type := {σ // D.IsSite σ}

instance : Finite D.Site := by
  obtain ⟨_, h⟩ := w.exists_small 0
  have := (h.helperTags N.me).finite
  have (ρ : D.Rt) : Finite {x // (D.heads ρ).IsVertex D.below x} := Head.finite_isVertex
  refine .of_injective (β := (Σ ρ, {x // (D.heads ρ).IsVertex D.below x}) × Conts N ×
    {t // ∃ k g, w.ground.IsHTag N.me k g t}) (fun σ => (⟨_, _, σ.2.vertex⟩, σ.1.c, ⟨_, _, _, σ.2.tag⟩)) ?_
  rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ ⟨⟩
  rfl

/-- The helper name for which an edge name or an input name stands. -/
def helperNameOf : D.Site × Option D.W.Ed ⊕ Conts N × D.V → HName w.p Nd C
  | .inl (σ, e) => ⟨σ.1.c.1, σ.1.t, true, D.pa (σ.1.ρ, σ.1.x, e)⟩
  | .inr u => inputHelperName u.1.1 (D.inp u.2)

/-- The noise factor of a cofactor index. -/
def legLane (d : Legs N) : N.chart.Lane := (⟨d.1.y.plane, d.2.name.plane⟩, d.1.a)

/-- The noise factor of a factor content. -/
def contLane (c : Conts N) : N.chart.Lane := legLane ⟨c.1.d, c.2.leg⟩

omit [Fintype Nd] in
/-- A nonempty tail is a site with the same factor content and helper tag. -/
theorem isSite_next (σ : D.Site) (e y) (h : (D.heads σ.1.ρ).next σ.1.x e = some y) : D.IsSite { σ.1 with x := y } :=
  ⟨σ.2.vertex.next h, σ.2.tag, σ.2.subset⟩

omit [Fintype Nd] in
/-- A cofactor index and the output grid of a sink form a factor content (Lemma 24.48(c)). -/
theorem isFactorContent_out (ρ) (d : Legs N) : N.IsFactorContent ⟨d.1, .final (D.out ρ)⟩ := ⟨d.2, D.terminal ρ⟩

omit [Fintype Nd] in
/-- The site x(f, d) of Section 25.3, at which a sink is multiplied by a summand of p_l. -/
theorem isSite_root (ρ) (d : Legs N) : D.IsSite ⟨.inl ρ, none, ⟨_, D.isFactorContent_out ρ d⟩, .final (D.out ρ)⟩ :=
  ⟨trivial, Sys.isFactorTag_final (D.terminal ρ), (Finset.union_subset
    ((Sys.contentWindow_final_subset d.2 (D.terminal ρ)).trans Finset.inter_subset_right)
    (Sys.tagSet_final ..).le).trans (D.head_win ρ).ge⟩

omit [Fintype Nd] in
/-- A cofactor index and the option of a helper index form a factor content, if the helper is the frame of the
cofactor's noise factor (Lemma 24.48(d)). -/
theorem isFactorContent_opt (c : Conts N) (t e j) (lam : Cores w D.J) (d : Legs N)
    (h : N.chart.helper (contLane c) e = N.chart.frame (legLane d)) :
    N.IsFactorContent ⟨d.1, N.optOf (helperIndexOf N ⟨c.1, t, e, j⟩ lam)⟩ :=
  ⟨d.2, h.symm, c.2.feasible_old, isLaneCore_coreAtoms ..⟩

omit [Fintype Nd] in
/-- The site x(i, y; d) of Section 25.3, at which a candidate planted in H_h is multiplied by a summand of p_l. -/
theorem isSite_leg (u lam) (d : Legs N) (h : N.chart.helper (contLane u.1) false = N.chart.frame (legLane d)) :
    D.IsSite ⟨.inr (u, lam, false), none, ⟨_, D.isFactorContent_opt u.1 .none false (D.inp u.2) lam d h⟩,
      N.coarseOf (D.inputHelperIndex u lam)⟩ :=
  ⟨trivial, Sys.isFactorTag_coarseOf (D.isHelperIndex_inputHelperIndex u lam) h.symm, Finset.union_subset
    ((Sys.contentWindow_optOf_subset d.2 (D.isHelperIndex_inputHelperIndex u lam) h.symm).trans
      Finset.inter_subset_right)
    (Sys.winOf_subset_helperWindow _)⟩

omit [Fintype Nd] in
/-- The site x(i, y; a) of Section 25.3, at which a planted candidate is multiplied by the mask on the other side. -/
theorem isSite_half (u lam a) : D.IsSite ⟨.inr (u, lam, a), none, u.1, N.halfOf (D.inputHelperIndex u lam) a⟩ :=
  ⟨trivial, Sys.isFactorTag_halfOf (D.isHelperIndex_inputHelperIndex u lam) rfl a, Finset.union_subset
    (Sys.contentWindow_subset_helperWindow (D.inputHelperIndex u lam) a)
    (Sys.tagSet_halfOf_subset (D.isHelperIndex_inputHelperIndex u lam) rfl a)⟩

/-- The index sets, windows and spaces of a noise design with factor data. The spaces `H₀` and `Q₀` are those of the
helper names for which no name stands. -/
@[reducible] noncomputable def geo (S : Keys.Sub X) : Geo X where
  Ln := N.chart.Lane
  G := Frame
  V := D.V
  Leg := Legs N
  Cont := Conts N
  Site := D.Site
  finSite := .ofFinite _
  Ed := Option D.W.Ed
  Root := D.Root
  Core := Cores w D.J
  frame := N.chart.frame
  helper := N.chart.helper
  legLane := legLane
  contLane := contLane
  legWin d := N.cofactorWindow d.1
  contWin c := N.contentWindow c.1
  v₀ := D.v₀
  cont σ := σ.1.c
  tagWin σ := D.spotWin σ.1
  rank σ := rank D.L σ.1.x
  scal σ := scal σ.1.x
  next σ e := ((D.heads σ.1.ρ).next σ.1.x e).pmap (fun y h => ⟨_, D.isSite_next σ e y h⟩) fun _ h => h
  hwin n lam := N.helperWindow (helperIndexOf N (D.helperNameOf n) lam)
  rootFrame := D.frame
  siteRoot ρ d _ := ⟨_, D.isSite_root ρ d⟩
  siteLeg u lam d h := ⟨_, D.isSite_leg u lam d h⟩
  siteHalf u lam a := ⟨_, D.isSite_half u lam a⟩
  optCont v lam d h := ⟨_, D.isFactorContent_opt v.1.1.c v.1.1.t true (D.pa (v.1.1.ρ, v.1.1.x, v.2)) lam d h⟩
  S := S
  B := N.chart.B
  H₀ g := ⨆ (v) (_ : N.IsHelperIndex v ∧ v.frame N.me = g ∧ v.toHName ∉ Set.range D.helperNameOf),
    Bl (N.helperWindow v false)
  Q₀ l e := ⨆ (v) (_ : N.IsHelperIndex v ∧ v.lane = (l.1.1, l.2) ∧ v.e = e ∧ v.toHName ∉ Set.range D.helperNameOf),
    Bl (N.helperWindow v true)

variable (C₀ : D.Root → Table X) (coef : D.W.Wire → D.W.Ed → Table X) (val : D.W.Wire → Table X)

/-- The table by which a program multiplies its entries: `C₀` for a sink and 1 for a candidate. -/
def headTable : D.Rt → Table X := Sum.elim C₀ fun _ => 1

/-- The coefficients of the edges of the sites, formed from the wire tables. -/
def tabs (σ : D.Site) (e : Option D.W.Ed) : Table X := tab (D.headTable C₀ σ.1.ρ) coef σ.1.x e

/-- The values of the sites, formed from the wire tables. -/
noncomputable def vals (σ : D.Site) : Table X := (D.heads σ.1.ρ).val (D.headTable C₀ σ.1.ρ) val σ.1.x

/-- The value of a sink: its table times the values of its two entries. -/
def sinkValue (ρ : D.Root) : Table X := (D.head ρ).val (C₀ ρ) val none

end Data

end Pke.IndependentFactors.Lane
