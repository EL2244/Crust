import ThreeXors.Compression.RunningTime.WindowsOfNoiseSpaces
import ThreeXors.IndependentFactors.RunningTime.ListingStackPrograms
import ThreeXors.IndependentFactors.RunningTime.NoiseFactorIndices
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CountingAndNaming

/-! # Computing the sites of the noise factors

Let the factor data (Definition 25.2) be computable in polynomial time (`UPrograms`). Then the sites of Definition 25.5
can be listed and, if there are enough numbers, an edge numbering can be chosen in polynomial time. With it, all basic
index sets and windows of the noise factors are computable (`UData.geo`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Lane.Data

open Pke.Keys Noise Unif

variable {Nd X : Type} {C : Codes} [Fintype Nd] [Fintype X] [DecidableEq X] {w : World Nd C X} {N : Sys w}

/-- Encodings of the index sets in factor data: positions of hidden bits, products of pads, sinks, wires and edges. -/
class IsCoded (D : Data N) : Type where
  [bit : Coded D.V] [index : Coded D.J] [root : Coded D.Root] [wires : D.W.IsCoded]

attribute [instance_reducible, instance] IsCoded.bit IsCoded.index IsCoded.root IsCoded.wires

variable (D : Data N) [c : D.IsCoded]

instance (pa) : IsCoded { D with pa := pa } :=
  { bit := c.bit, index := c.index, root := c.root, wires := c.wires }

variable [Coded Nd] [C.IsCoded]

noncomputable instance : Coded D.Spot := .comap (fun σ => (σ.ρ, σ.x, σ.c, σ.t)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by simp

noncomputable instance (S : Keys.Sub X) : (D.geo S).IsCoded := {}

end Pke.IndependentFactors.Lane.Data

namespace Pke.IndependentFactors.Time

open Pke.Keys Noise Lane Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {w : ∀ a, World (Nd a) (C a) (X a)} {N : ∀ a, Sys (w a)}

/-- An optional element of a subtype is encoded without its proof. -/
private theorem enc_option_subtype {β : Type} [Coded β] {p : β → Prop} (o : Option (Subtype p)) :
    enc o = enc (o.map Subtype.val) := by cases o <;> rfl

/-! ## Cofactor indices, factor contents and helper indices -/

namespace USys
variable (h : USys e N) {J : α → Type} [∀ a, Coded (J a)]
include h

/-- The cofactor indices of a computable noise design can be listed. -/
theorem legs : Unif.Listed e fun a => Legs (N a) := h.sized.few_cofactorIndices.listed

/-- The factor contents can be listed. -/
theorem conts : Unif.Listed e fun a => Conts (N a) := h.sized.few_factorContents.listed

/-- The node pairs can be listed. -/
theorem cores [∀ a, Finite (J a)] (hJ : Unif.Listed e J) : Unif.Listed e fun a => Cores (w a) (J a) := by
  have := h.world.sys.nodes
  have := h.world.sys.depth
  have := h.world.sys.mid
  ptime
@[ptime] theorem ptime_helperIndexOf {n : ∀ a, HName (w a).p (Nd a) (C a)} {lam : ∀ a, Cores (w a) (J a)}
    (hn : PTime e n) (hlam : PTime e lam) : PTime e fun a => helperIndexOf (N a) (n a) (lam a) := by
  have := h.world.ground
  have := h.me
  unfold Lane.helperIndexOf coreAtoms
  ptime

end USys

/-! ## Programs -/

section Spot
variable {D : ∀ a, Data (N a)} [∀ a, (D a).IsCoded] {σ : ∀ a, (D a).Spot}
omit [∀ a, Fintype (Nd a)] [∀ a, Coded (X a)]

/-- The program of a site. -/
@[ptime] theorem ptime_spotRoot (h : PTime e σ) : PTime e fun a => (σ a).ρ := PTree.fst h
@[ptime] theorem ptime_spotVertex (h : PTime e σ) : PTime e fun a => (σ a).x := (PTree.snd h).fst
@[ptime] theorem ptime_spotCont (h : PTime e σ) : PTime e fun a => (σ a).c := (PTree.snd h).snd.fst
@[ptime] theorem ptime_spotTag (h : PTime e σ) : PTime e fun a => (σ a).t := (PTree.snd h).snd.snd
@[ptime] theorem ptime_spot {ρ x c t} (hρ : PTime e ρ) (hx : PTime e x) (hc : PTime e c) (ht : PTime e t) :
    PTime e fun a => (⟨ρ a, x a, c a, t a⟩ : (D a).Spot) := hρ.pair (hx.pair (hc.pair ht))
end Spot

/-- Factor data (Definition 25.2) are computable in polynomial time: the noise design, the wire system, the wires, frame
and output grid of each sink, the input names and the item wires. -/
structure UPrograms (e : α → Unif.Tree) (D : ∀ a, Data (N a)) [∀ a, (D a).IsCoded] : Prop where
  sys : USys e N
  indices : Unif.Listed e fun a => (D a).J
  wires : UWires e fun a => (D a).below
  v₀ : PTime e fun a => (D a).v₀
  head : PTime e fun a ρ => ((D a).head ρ).wire
  frame : PTime e fun a => (D a).frame
  out : PTime e fun a => (D a).out
  inp : PTime e fun a => (D a).inp
  item : PTime e fun a => (D a).item

/-- Factor data are computable in polynomial time together with their edge numbering. -/
structure UData (e : α → Unif.Tree) (D : ∀ a, Data (N a)) [∀ a, (D a).IsCoded] : Prop extends UPrograms e D where
  pa : PTime (ext e fun a => (D a).Rt × Option (List (D a).W.Wire) × Option (D a).W.Ed) fun p => (D p.1).pa p.2

namespace UPrograms
variable {D : ∀ a, Data (N a)} [∀ a, (D a).IsCoded] (h : UPrograms e D) {ρ : ∀ a, (D a).Rt} {σ : ∀ a, (D a).Spot}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPrograms e' fun a => D (φ a) :=
  ⟨h.sys.pull φ hφ, h.indices.pull φ hφ, h.wires.pull φ hφ, h.v₀.pull φ hφ, h.head.pull φ hφ, h.frame.pull φ hφ,
    h.out.pull φ hφ, h.inp.pull φ hφ, h.item.pull φ hφ⟩

attribute [ptime] indices wires v₀ frame out inp item

@[ptime] theorem bits : Unif.Listed e fun a => (D a).V := h.inp.listed

/-- The sinks can be listed. -/
@[ptime] theorem roots : Unif.Listed e fun a => (D a).Root := h.frame.listed
theorem cores : Unif.Listed e fun a => Cores (w a) (D a).J := h.sys.cores h.indices

/-- The programs can be listed. There is one for each sink and one for each item wire. -/
theorem programs : Unif.Listed e fun a => (D a).Rt :=
  h.roots.sum ((h.sys.conts.prod h.bits).prod (h.cores.prod (.const _)))

/-- The two wires whose product a program evaluates. -/
@[ptime] theorem headsWire (hρ : PTime e ρ) : PTime e fun a => ((D a).heads (ρ a)).wire := by
  refine .sumCases (f := fun a ρ => ((D a).heads ρ).wire) hρ h.head.unlam ?_
  unfold Data.heads
  ptime

/-- The window of a program. -/
@[ptime] theorem headsWin (hρ : PTime e ρ) : PTime e fun a => ((D a).heads (ρ a)).win := by
  have := h.sys
  have := h.sys.world
  refine .sumCases (f := fun a ρ => ((D a).heads ρ).win) hρ (.congr (by ptime) fun p => (D p.1).head_win p.2) ?_
  unfold Data.heads Data.inputHelperIndex inputHelperName
  ptime

/-- The window of a site, which is the union of the sets of its content and its tag. -/
@[ptime] theorem spotWin (hσ : PTime e σ) : PTime e fun a => (D a).spotWin (σ a) := by
  have := h.sys
  unfold Data.spotWin
  ptime
@[ptime] theorem next {x y} (hρ : PTime e ρ) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => ((D a).heads (ρ a)).next (x a) (y a) := h.wires.next (h.headsWire hρ) hx hy

/-- The vertices of a program can be listed. -/
theorem fewVertex (hρ : PTime e ρ) : UFew e fun a => ((D a).heads (ρ a)).IsVertex (D a).below :=
  h.wires.fewVertex (h.headsWire hρ)

/-- The sites can be listed: go through all programs, vertices, contents and tags, and test the inclusion of windows. -/
theorem fewSite : UFew e fun a => (D a).IsSite := by
  have := h.sys
  have := h.sys.world.ground
  have := h.sys.me
  have := h.sys.conts
  exact UFew.congr (P := fun a σ => ∃ ρ x, ((D a).heads ρ).IsVertex (D a).below x ∧ ∃ (c : Conts (N a)) (t : _),
      (N a).IsFactorTag c.1.lane t ∧ (D a).spotWin ⟨ρ, x, c, t⟩ ⊆ ((D a).heads ρ).win ∧ σ = ⟨ρ, x, c, t⟩)
    (.any h.programs (((h.pull _ ptree_ext).fewVertex .var).ex (.any (by ptime)
      (.ex (UGround.few_helperTags (by ptime) (by ptime) (by ptime) (by ptime)) (by ptime))))) fun _ _ =>
    ⟨fun hσ => ⟨_, _, hσ.1, _, _, hσ.2, hσ.3, rfl⟩, fun ⟨_, _, hx, _, _, ht, sub, eq⟩ => eq ▸ ⟨hx, ht, sub⟩⟩
theorem sites : Unif.Listed e fun a => (D a).Site := h.fewSite.listed

/-- If there are enough numbers, an edge numbering can be chosen in polynomial time. -/
theorem exists_numbered {k : α → ℕ} (few : ∀ a, (D a).Few (k a))
    (hn : ∀ a, Fintype.card (C a).Chunk ^ (8 * k a) ≤ (N a).nH true) :
    ∃ pa : ∀ a, (D a).Rt × Option (List (D a).W.Wire) × Option (D a).W.Ed → ℕ,
      (UData e fun a => { D a with pa := pa a }) ∧ ∀ a, Data.Numbered { D a with pa := pa a } := by
  have := h.wires.edges
  have edges : UFew e fun a (x : (D a).Rt × Option (List (D a).W.Wire) × Option (D a).W.Ed) =>
      ((D a).heads x.1).IsVertex (D a).below x.2.1 :=
    UFew.congr (P := fun a y => ∃ ρ x, ((D a).heads ρ).IsVertex (D a).below x ∧ ∃ z, y = (ρ, x, z))
      (.any h.programs (((h.pull _ ptree_ext).fewVertex .var).ex (by ptime))) fun _ _ =>
      ⟨fun hx => ⟨_, _, hx, _, rfl⟩, fun ⟨_, _, hx, _, eq⟩ => eq ▸ hx⟩
  obtain ⟨pa, hpa, good⟩ := edges.exists_injOn_lt (fun a =>
    (((((few a).programs.sigma (few a).vertices).prod (few a).edges).of_range (fun x => (x.1.1, x.1.2.1, x.2))
      fun x hx => ⟨(⟨x.1, x.2.1, hx⟩, x.2.2), rfl⟩).mono)) hn
  exact ⟨pa, ⟨{ h with }, hpa⟩, fun a =>
    ⟨by simpa only [Data.heads_update] using (good a).1, fun x _ => (good a).2 x⟩⟩

end UPrograms

namespace UData
variable {D : ∀ a, Data (N a)} [∀ a, (D a).IsCoded] (h : UData e D)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UData e' fun a => D (φ a) :=
  ⟨h.toUPrograms.pull φ hφ, h.pa.pull _ (hφ.ext_map _)⟩

@[ptime] theorem ptime_helperNameOf {n : ∀ a, (D a).Site × Option (D a).W.Ed ⊕ Conts (N a) × (D a).V} (hn : PTime e n) :
    PTime e fun a => (D a).helperNameOf (n a) := by
  have := h.toUPrograms
  have := h.pa
  unfold Data.helperNameOf inputHelperName
  ptime

/-- The basic index sets and windows that factor data define are computable. -/
theorem geo (S : ∀ a, Keys.Sub (X a)) : UGeo e fun a => (D a).geo (S a) := by
  have := h.toUPrograms
  have := h.sys
  have := h.cores
  have := h.wires.edges
  have := h.sys.legs
  have := h.sys.conts
  have := h.sites
  -- The site at the tail of an edge.
  have next : PTime (ext (ext e fun a => (D a).Site) fun p => Option (D p.1).W.Ed) fun p =>
      (((D p.1.1).heads p.1.2.1.ρ).next p.1.2.1.x p.2).map fun y => { p.1.2.1 with x := y } := by ptime
  have edges := h.wires.edges.option
  -- The sites of the unknown terms (III), (I) and (II), and the factor content of (VI).
  have half : PTime (ext (ext (ext e fun a => Conts (N a) × (D a).V) fun p => Cores (w p.1) (D p.1).J) fun _ => Bool)
      fun p => (⟨.inr (p.1.1.2, p.1.2, p.2), none, p.1.1.2.1,
        (N _).halfOf (helperIndexOf (N _) ((D _).helperNameOf (.inr p.1.1.2)) p.1.2) p.2⟩ : (D _).Spot) := by ptime
  have root : PTime (ext e fun a => ((D a).geo (S a)).RootArg) fun p =>
      ((.inl p.2.1.1 : (D _).Rt), (none : Option (List (D p.1).W.Wire)),
        (⟨p.2.1.2.1, .final ((D _).out p.2.1.1)⟩ : LCont ..), (.final ((D _).out p.2.1.1) : HTag (C p.1) _)) := by
    ptime
  have leg : PTime (ext e fun a => ((D a).geo (S a)).LegArg) fun p =>
      let v := helperIndexOf (N _) ((D _).helperNameOf (.inr p.2.1.1)) p.2.1.2.1
      ((.inr (p.2.1.1, p.2.1.2.1, false) : (D _).Rt), (none : Option (List (D p.1).W.Wire)),
        (⟨p.2.1.2.2.1, (N _).optOf v⟩ : LCont ..), (N _).coarseOf v) := by ptime
  have opt : PTime (ext e fun a => ((D a).geo (S a)).OptArg) fun p =>
      (⟨p.2.1.2.2.1, (N _).optOf (helperIndexOf (N _) ((D _).helperNameOf (.inl p.2.1.1)) p.2.1.2.1)⟩ : LCont ..) := by
        ptime
  -- Everything else is read off the noise design.
  exact {
    frames := .const _
    bits := h.bits
    edges := h.wires.edges.option
    cores := h.cores
    frame := h.sys.chart.frame
    helper := h.sys.chart.helper
    legLane := .lam h.sys.legs (show PTime _ fun p : Σ a, Legs (N a) => (p.2.1.y.plane, p.2.1.a) by ptime)
    contLane := .lam h.sys.conts (show PTime _ fun p : Σ a, Conts (N a) => (p.2.1.d.y.plane, p.2.1.d.a) by ptime)
    legWin := show PTime e fun a (d : Legs (N a)) => (N a).cofactorWindow d.1 by ptime
    contWin := show PTime e fun a (c : Conts (N a)) => (N a).contentWindow c.1 by ptime
    v₀ := h.v₀
    cont := show PTime e fun a (σ : (D a).Site) => σ.1.c by ptime
    tagWin := show PTime e fun a (σ : (D a).Site) => (D a).spotWin σ.1 by ptime
    scal := .lam h.sites (.lam (edges.pull _ ptree_ext) (((h.wires.pull _ ptree_ext).pull _ ptree_ext).scal
      (ptime_spotVertex PTime.var.weaken.subtypeVal) .var))
    next := .lam h.sites (.lam (edges.pull _ ptree_ext) (PTree.congr next fun p =>
      (enc_option_subtype _).trans (congrArg enc (by simp [Option.map_pmap]))))
    hwin := show PTime e fun a n lam s => (N a).helperWindow (helperIndexOf (N a) ((D a).helperNameOf n) lam) s by ptime
    rootFrame := h.frame
    siteHalf := .lam (h.sys.conts.prod h.bits) (.lam (h.cores.pull _ ptree_ext) (.lam (.const _) half))
    root := root
    leg := leg
    opt := opt }

end UData

end Pke.IndependentFactors.Time
