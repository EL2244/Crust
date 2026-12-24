import ThreeXors.Compression.NoiseSpaces.IntersectionsOfGrids
import ThreeXors.Compression.NoiseSpaces.StatesAndMoves

/-! # Noise products, names and main cofactors

Definition 24.43. Every product in the noise halves its bias, so each noise product (`Plane`) must cancel many unknown
terms. These are told apart by names. A name has a carrier (`Cont`), which describes the window of its unknown terms,
and two disjoint halves, one for each noise factor (`Lane`). A window of a main cofactor is the carrier together with
one half, cut by a core and a tag. The data of such a window form a cofactor index (`Leg`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

/-- A configuration (Definition 24.21): the constants, a palette, a set system and helper codes. -/
structure World (Nd : Type) (C : Codes) (X : Type) : Type where
  /-- The constants. -/
  p : Consts
  /-- The palette. -/
  L : Palette p Nd C
  /-- The set system. -/
  σ : System Nd C X
  /-- The helper codes. -/
  codes : HelperCodes C L.Chain
  /-- The number of neutral literals allowed in a base datum. -/
  nP : ℕ

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X]

namespace World

variable (w : World Nd C X)

/-- The atoms of the configuration. -/
abbrev At : Type := Atom w.p Nd C

/-- The grids of the configuration. -/
abbrev Gr : Type := Grid w.p Nd C

/-- The set of an atom. -/
noncomputable abbrev real (a : w.At) : Finset X := a.set w.σ

/-- The intersection of the sets of the atoms in `θ`. -/
noncomputable abbrev meet (θ : Finset w.At) : Finset X := θ.inf w.real

/-- The configuration in the abstract form that states and moves use. Its `Real` sets are the sheet-feasible sets, and
its `Terminal` atoms are the output grids. -/
@[reducible] noncomputable def ground : Ground Nd C X w.At where
  sys := w.σ
  lit := .lit
  lit_inj := Atom.lit_injective
  set := w.real
  set_lit _ := rfl
  Chain := w.L.Chain
  chain_disjoint _ h h' := Bool.false_ne_true (h.eq h')
  codes := w.codes
  Real c := w.L.Realizable c w.σ
  Terminal c a := ∃ x, w.L.Output c x ∧ a = .grid x
  n₀ := w.p.n₀
  nP := w.nP
  nB := w.p.nB
  le_nB := w.p.le_nB
  real_mono _ _ _ h h' := h'.mono h
  real_term _ _ h := h.term.imp fun _ h => ⟨h.1.mono (fun _ => Palette.colored_iff.1) le_rfl, h.2⟩
  real_terminal _ _ := Palette.realizable_outputs
  exists_terminal _ := ⟨_, _, Palette.output_empty, rfl⟩

@[simp] theorem ground_meet (θ : Finset w.At) : w.ground.meet θ = w.meet θ := rfl

end World

/-- A carrier: a state in the passes 0 and 1, and a grid in the later passes. -/
inductive Cont (p : Consts) (Nd : Type) (C : Codes) : Type
  | state (Y : Triple (Atom p Nd C))
  | win (x : Grid p Nd C)

/-- A noise product (Definition 24.43), that is, the index of one of the products z₀z₁ in the noise. -/
structure Plane (p : Consts) : Type where
  /-- The track. -/
  chain : Fam p.R
  /-- The level of the circuit whose unknown terms the product cancels. -/
  level : ℕ
  /-- The pass. -/
  pass : ℕ
  /-- The frame pair. -/
  slot : Slot
  /-- The kind. The reduction uses it to number the formats and types. -/
  kind : ℕ
  /-- The number of the reference label. -/
  id : ℕ

/-- A noise factor: a noise product and a side. -/
abbrev Lane (p : Consts) : Type := Plane p × Bool

/-- A name (Definition 24.43): a noise product, a carrier and a number. -/
structure Name (p : Consts) (Nd : Type) (C : Codes) : Type where
  /-- The noise product. -/
  plane : Plane p
  /-- The carrier. -/
  x : Cont p Nd C
  /-- A number that tells names with the same carrier apart. The reduction uses it for the unknown. -/
  j : ℕ

/-- A cofactor index (Definition 24.43): a name, a side, a core and a tag. It indexes one window of the space L of a
main cofactor. -/
structure Leg (p : Consts) (Nd : Type) (C : Codes) : Type where
  /-- The name. -/
  y : Name p Nd C
  /-- The side. -/
  a : Bool
  /-- The core. -/
  K : Finset (Lit Nd C)
  /-- The tag, a grid inside the window of the wire whose value is planted. -/
  ϑ : Grid p Nd C

section
variable {p : Consts}

/-- The prestate Y(x, Θ) of a carrier and a set of tags. A state is left as it is, and a grid is cut by the tags in the
upper zone. -/
noncomputable def Cont.prestate : Cont p Nd C → Finset (Atom p Nd C) → Triple (Atom p Nd C)
  | .state Y, _ => Y
  | .win x, ϑ => .plain (true, insert (.grid x) ϑ)

/-- The noise products that occur in the noise, if the levels go up to `L₀` and there are `nI` reference labels. -/
structure Plane.Valid (L₀ nI : ℕ) (π : Plane p) : Prop where
  level : π.level ≤ L₀
  pass : π.pass ≤ p.R
  kind : π.kind < p.nK
  id : π.id < nI

/-- The frame g(l) of a noise factor. -/
def Lane.frame (l : Lane p) : Frame := l.1.slot l.2

/-- The sort of a noise factor on the sheet `c`: the variant of its frame pair, and its side. -/
noncomputable def Lane.sort (c : Bool) (l : Lane p) : Srt := (l.1.slot.type c, l.2)

/-- The helper h(l, e) of a noise factor, for the mode `e`. -/
noncomputable def Lane.helper (c : Bool) (l : Lane p) (e : Bool) : Helper := (l.sort c, e)

/-- The noise factor of a cofactor index. -/
def Leg.lane (d : Leg p Nd C) : Lane p := (d.y.plane, d.a)

/-- The prestate of a cofactor index: its carrier with its own tag. -/
noncomputable def Leg.taggedState (d : Leg p Nd C) : Triple (Atom p Nd C) := d.y.x.prestate {.grid d.ϑ}

end

variable {w : World Nd C X}

namespace World

variable (w) (c : Bool)

/-- The region code of a noise product, in which its names have their halves. -/
def code (π : Plane w.p) : C.Region := w.L.pl c π.chain π.pass

/-- The half of the chunk string `z` on the side `a`, cut by the core `K`. -/
noncomputable def half (π : Plane w.p) (z : C.Area → C.Chunk) (a : Bool) (K : Finset (Lit Nd C)) : Finset X :=
  w.σ.meet K ∩ w.σ.coded a (w.code c π) z

/-- The term ζ_a(z, K), which lies inside that half. -/
noncomputable def zeta (π : Plane w.p) (z : C.Area → C.Chunk) (a : Bool) (K : Finset (Lit Nd C)) :
    Finset (Lit Nd C) :=
  insert (firstRegionLit a (w.code c π) (z (r₀ C))) K

/-- The term ζ(z, z', K, K'), which lies inside the half of `z` on side 0 and that of `z'` on side 1. -/
noncomputable def zeta₂ (π : Plane w.p) (z z' : C.Area → C.Chunk) (K K' : Finset (Lit Nd C)) :
    Finset (Lit Nd C) :=
  K ∪ K' ∪ pieceOf (w.code c π) z z'

/-- The grid fits the reference label of the noise product `π`. -/
def FitsPlane (π : Plane w.p) (x : w.Gr) : Prop := ∀ h : π.id < w.L.nI, w.L.Fits c (w.L.ids ⟨π.id, h⟩) x

/-- The cell of a noise product: the literal of one part of a partition, which the cores of both sides may contain. -/
def cellOf (π : Plane w.p) : Lit Nd C :=
  .part true (w.L.cell c π.chain π.pass π.kind).1 (w.L.cell c π.chain π.pass π.kind).2

/-- The pool for the cores on the side `a`. On side 1 it has only the literal `cellOf`. On side 0 it also has the
literals of the product's color that are not of its region code and do not conflict with `cellOf`. -/
def CoreLit (π : Plane w.p) (a : Bool) (l : Lit Nd C) : Prop :=
  l = w.cellOf c π ∨ a = false ∧ w.L.litColor l = some (c, π.chain, max π.pass 1) ∧
    source l ≠ some (.inl (w.code c π)) ∧ ¬l.Clash (w.cellOf c π)

/-- A core of the noise factor `(π, a)`: a short term, inside whose set a planted factor respects its cut. -/
def IsCore (π : Plane w.p) (a : Bool) (K : Finset (Lit Nd C)) : Prop := Fresh (w.CoreLit c π a) w.p.nC K

end World

namespace Datum

variable (p : Datum w.ground)

/-- The set of a carrier. -/
noncomputable def cset : Cont w.p Nd C → Finset X
  | .state Y => p.stateSet Y
  | .win x => x.set w.σ

/-- The carriers of a noise product: the states of its frame pair in the passes 0 and 1, and afterward the contents of
its track and pass that fit its reference label. -/
def IsCarrier (π : Plane w.p) : Cont w.p Nd C → Prop
  | .state Y => π.pass ≤ 1 ∧ p.IsState π.slot Y
  | .win x => w.L.Content p.me π.chain π.pass x ∧ w.FitsPlane p.me π x

/-- The window of a main cofactor with the carrier `x`, the half `H` and the tag `ϑ`. The tag always cuts the half, and
it cuts the carrier too if that is a grid. -/
noncomputable def leg (x : Cont w.p Nd C) (H : Finset X) (ϑ : w.Gr) : Finset X :=
  match x with
  | .state Y => p.stateSet Y ∪ H ∩ ϑ.set w.σ
  | .win x => (x.set w.σ ∪ H) ∩ ϑ.set w.σ

end Datum

/-- A noise design without the maps enc₂ and enc₃: a base datum, the map enc₁, the number of levels and the sizes of the
index sets. -/
structure Sized (w : World Nd C X) : Type extends Datum w.ground where
  /-- The highest level. -/
  L₀ : ℕ
  /-- The size of the set I_cof, from which names take their numbers. -/
  nLeg : ℕ
  /-- For each mode, the size of the set from which helper names take their numbers. -/
  nH : Bool → ℕ

namespace Sized

variable (G : Sized w)

/-- The names of the design: a noise product, one of its carriers, and a number in range. -/
structure IsName (y : Name w.p Nd C) : Prop where
  plane : y.plane.Valid G.L₀ w.L.nI
  cont : G.IsCarrier y.plane y.x
  lt : y.j < G.nLeg

/-- The cofactor indices of the design: a name, a core for the side, and a tag of the noise product. -/
structure IsLeg (d : Leg w.p Nd C) : Prop where
  name : G.IsName d.y
  core : w.IsCore G.me d.y.plane d.a d.K
  tag : w.L.TagOf G.me d.y.plane.chain d.ϑ
  fits : w.FitsPlane G.me d.y.plane d.ϑ

end Sized

end Pke.IndependentFactors.Noise
