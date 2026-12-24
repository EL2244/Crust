import ThreeXors.Compression.Noise.NoisePolynomial
import ThreeXors.Compression.NoiseSpaces.NoiseProductsAndNames

/-! # The spaces of a noise design

Construction 24.46. Each space of the noise is a sum of spaces `Bl W`, and this file lists their windows `W`. They all
follow from the windows of the main cofactors, in the space L. A window of the space C of shifts is what remains of one
of these after a move. Helper names are attached to each window of C, and their two halves extend it to a window of a
helper frame and a window of the space Q.

`Sys.chart` is the resulting noise specification. The file also defines the states of the induced terms
(`Sys.inducedState`, Definition 24.52). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {w : World Nd C X} {p : Consts}

/-- A factor content: a cofactor index, and an option for the frame of its noise factor. It indexes one window of the
space C. -/
structure LCont (p : Consts) (Nd : Type) (C : Codes) : Type where
  /-- The cofactor index. -/
  d : Leg p Nd C
  /-- The option. -/
  ς : Opt C (Atom p Nd C)

/-- The noise factor of a factor content. -/
def LCont.lane (c : LCont p Nd C) : Lane p := c.d.lane

/-- A helper name: a factor content, a helper tag, a mode and a number. -/
structure HName (p : Consts) (Nd : Type) (C : Codes) : Type where
  /-- The factor content. -/
  c : LCont p Nd C
  /-- The helper tag. -/
  t : HTag C (Atom p Nd C)
  /-- The mode, `false` for the inputs and `true` for the edges. -/
  e : Bool
  /-- A number that tells helper names with the same data apart. -/
  j : ℕ

/-- A helper index: a helper name and a factor core. It indexes one window of a helper frame and one of the space Q. -/
structure HelperIndex (p : Consts) (Nd : Type) (C : Codes) : Type extends HName p Nd C where
  /-- The factor core. -/
  lam : Finset (Atom p Nd C)

/-- The noise factor of a helper name. -/
def HName.lane (v : HName p Nd C) : Lane p := v.c.lane

/-- The helper h(v) of a helper name, on the sheet `c`. -/
noncomputable def HName.helper (c : Bool) (v : HName p Nd C) : Helper := v.lane.helper c v.e

/-- The helper of a helper name, as a frame. -/
noncomputable def HName.frame (c : Bool) (v : HName p Nd C) : Frame := some (c, v.helper c)

/-- A window index of any of the spaces: an output grid (for S and M), a set of atoms (P), a base term (B), a cofactor
index (L), a factor content (C), or a helper index with one of its two windows (`false` for H and M, `true` for Q). -/
inductive WIdx (p : Consts) (Nd : Type) (C : Codes) : Type
  | atom (a : Atom p Nd C)
  | set (θ : Finset (Atom p Nd C))
  | base (β : Finset (Atom p Nd C))
  | leg (d : Leg p Nd C)
  | cont (c : LCont p Nd C)
  | helper (a : Bool) (v : HelperIndex p Nd C)

/-- The symbols for the spaces in the table of Construction 24.46. The space S absorbs the final tables, and P has the
shifts of the first component. A noise factor has its main cofactor in L, its shifts in C, its table t in B and its
tables q in Q. The table m_g of a frame lies in M, whose summand H comes from the helper names. -/
inductive Spc (p : Consts) : Type
  | S
  | P
  | L (l : Lane p)
  | C (l : Lane p)
  | B (l : Lane p)
  | Q (l : Lane p) (e : Bool)
  | H (g : Frame)
  | M (g : Frame)

/-- The four tables of a noise factor, by the symbols of their spaces: t in B, the two tables q in Q, and the main
cofactor p in L. -/
inductive Sym : Type
  | B
  | Q (e : Bool)
  | L
  deriving DecidableEq

instance : Fintype Sym := ⟨{.B, .Q false, .Q true, .L}, by rintro (_ | (_ | _) | _) <;> simp⟩

/-- The space of one of the tables of the noise factor `l`. -/
def Sym.spc (l : Lane p) : Sym → Spc p
  | .B => .B l
  | .Q e => .Q l e
  | .L => .L l

/-- The frame that multiplies this table in the noise factor `l`. The table t has none, so we repeat the frame of the
other side, using m_g m_g = m_g. -/
noncomputable def Sym.frame (c : Bool) (l : Lane p) : Sym → Frame
  | .B => l.1.slot !l.2
  | .Q e => some (c, l.helper c e)
  | .L => l.frame

/-- The frame pair σ(V) that stands in front of this table in an induced term, as in equation (24.2). -/
noncomputable def Sym.slot (c : Bool) (l : Lane p) (V : Sym) : Slot :=
  Function.update l.1.slot l.2 (V.frame c l)

noncomputable instance : DecidableEq (Cont p Nd C) := Classical.decEq _
noncomputable instance : DecidableEq (Plane p) := Classical.decEq _
noncomputable instance : DecidableEq (Name p Nd C) := Classical.decEq _
noncomputable instance : DecidableEq (Leg p Nd C) := Classical.decEq _
noncomputable instance : DecidableEq (LCont p Nd C) := Classical.decEq _
noncomputable instance : DecidableEq (HName p Nd C) := Classical.decEq _
noncomputable instance : DecidableEq (HelperIndex p Nd C) := Classical.decEq _
noncomputable instance : DecidableEq (WIdx p Nd C) := Classical.decEq _

namespace Sized

variable (G : Sized w)

/-- The factor contents of the design. -/
structure IsFactorContent (c : LCont w.p Nd C) : Prop where
  leg : G.IsLeg c.d
  opt : G.IsOpt c.lane.frame c.ς

/-- The helper names of the design. -/
structure IsHName (v : HName w.p Nd C) : Prop where
  cont : G.IsFactorContent v.c
  tag : w.ground.IsHTag G.me (v.helper G.me) v.lane.frame v.t
  lt : v.j < G.nH v.e

/-- The helper indices of the design. -/
structure IsHelperIndex (v : HelperIndex w.p Nd C) : Prop extends G.IsHName v.toHName where
  core : w.ground.IsLaneCore G.me (v.helper G.me) v.lam

/-- The helper tags of the noise factor `l`: those for its frame and its helper for the edges. -/
def IsFactorTag (l : Lane w.p) (t : HTag C (Atom w.p Nd C)) : Prop :=
  w.ground.IsHTag G.me (l.helper G.me true) l.frame t

/-- The paper's old(c): the old part of the move that a factor content describes. -/
noncomputable def oldOf (c : LCont w.p Nd C) : ZTerm (Atom w.p Nd C) := G.oldPart c.d.taggedState c.d.a c.ς

/-- The window indices of each space, as in the table of Construction 24.46. -/
def IsIdx : Spc w.p → WIdx w.p Nd C → Prop
  | .S, .atom ψ => w.ground.Terminal G.me ψ
  | .P, .set θ => θ ∈ G.PP
  | .L l, .leg d => G.IsLeg d ∧ d.lane = l
  | .C l, .cont c => G.IsFactorContent c ∧ c.lane = l
  | .B l, .base β => w.ground.IsBase G.me (l.sort G.me) β
  | .Q l e, .helper a v => a = true ∧ G.IsHelperIndex v ∧ v.lane = l ∧ v.e = e
  | .H g, .helper a v => a = false ∧ G.IsHelperIndex v ∧ v.frame G.me = g
  | .M _, .atom φ => w.ground.Terminal (!G.me) φ
  | .M g, .helper a v => a = false ∧ G.IsHelperIndex v ∧ v.frame G.me = g
  | _, _ => False

/-- The noise products of the design. -/
abbrev Planes : Type := {π : Plane w.p // π.Valid G.L₀ w.L.nI}

end Sized

/-- A noise design (Construction 24.46). It adds the maps that encode names and helper names as chunk strings. -/
structure Sys (w : World Nd C X) : Type extends Sized w where
  /-- The chunk string of a name. It depends only on the carrier and the number, and differs for different names of one
  noise product. -/
  enc₂ : Name w.p Nd C → C.Area → C.Chunk
  enc₂_inj : ∀ y y', toSized.IsName y → toSized.IsName y' → y.plane = y'.plane → enc₂ y = enc₂ y' → y = y'
  enc₂_congr : ∀ y y', y.x = y'.x → y.j = y'.j → enc₂ y = enc₂ y'
  /-- The chunk string of a helper name. -/
  enc₃ : HName w.p Nd C → C.Area → C.Chunk
  enc₃_injOn : Set.InjOn enc₃ {v | toSized.IsHName v}

namespace Sys

variable (N : Sys w)

/-- The half H(d) of a cofactor index. -/
noncomputable def half (d : Leg w.p Nd C) : Finset X := w.half N.me d.y.plane (N.enc₂ d.y) d.a d.K

/-- The set w(d): the carrier of a cofactor index together with its half, before the tag cuts them. -/
noncomputable def untaggedWindow (d : Leg w.p Nd C) : Finset X := N.cset d.y.x ∪ N.half d

/-- The window 𝓛(d) of a cofactor index, in the space L. -/
noncomputable def cofactorWindow (d : Leg w.p Nd C) : Finset X := N.leg d.y.x (N.half d) d.ϑ

/-- The window D_c of a factor content, in the space C. It is the set of the move, together with what the option's
coarse window leaves of the tagged half in the upper zone. -/
noncomputable def contentWindow (c : LCont w.p Nd C) : Finset X :=
  N.moveSet c.d.taggedState c.d.a c.ς ∪
    N.half c.d ∩ c.d.ϑ.set w.σ ∩ w.ground.ztermSet (true, w.ground.win N.me c.ς true)

/-- The set S(v), which separates the two halves of a helper name. In the upper zone it depends on the name. In the
lower zone it depends only on the helper and the old part of the move, as states require. -/
noncomputable def helperSet (v : HName w.p Nd C) : Finset X :=
  N.named (v.helper N.me) (N.oldOf v.c) ∪
    w.ground.zone true ∩ w.ground.highSet N.me true (v.helper N.me) (N.enc₃ v)

/-- The halves H₀ and H₁ of a helper index: the parts of its factor core outside and inside S(v). -/
noncomputable def helperHalf (v : HelperIndex w.p Nd C) (a : Bool) : Finset X :=
  bif a then w.ground.coreSet v.lam ∩ N.helperSet v.toHName else w.ground.coreSet v.lam \ N.helperSet v.toHName

/-- The set of a helper tag, for the helper of mode `e` of the noise factor `l`. -/
noncomputable def tagSet (l : Lane w.p) (e : Bool) (t : HTag C (Atom w.p Nd C)) : Finset X :=
  w.ground.winPairSet (w.ground.tagWin N.me (l.helper N.me e) t)

/-- The two windows of a helper index: w₀ for the helper frame, and w₁ for the space Q. Each is the window of the factor
content together with one half, and the helper tag cuts the half in w₁. -/
noncomputable def helperWindow (v : HelperIndex w.p Nd C) : Bool → Finset X
  | false => N.contentWindow v.c ∪ N.helperHalf v false
  | true => N.contentWindow v.c ∪ N.helperHalf v true ∩ N.tagSet v.lane v.e v.t

/-- The option ς(v, k) for the helper. Its set lies inside the window w₀. -/
noncomputable def optOf (v : HelperIndex w.p Nd C) : Opt C (Atom w.p Nd C) :=
  .helper (v.helper N.me) (N.oldOf v.c) v.lam (N.enc₃ v.toHName (r₀ C))

/-- The coarse window W_{v,k} of that option. -/
noncomputable def winOf (v : HelperIndex w.p Nd C) : WindowPair (Atom w.p Nd C) := w.ground.win N.me (N.optOf v)

/-- That coarse window as a helper tag, for the noise factors whose frame is this helper. -/
noncomputable def coarseOf (v : HelperIndex w.p Nd C) : HTag C (Atom w.p Nd C) :=
  .coarse (v.helper N.me) v.lam (N.enc₃ v.toHName (r₀ C))

/-- The helper tags t⁻ and t⁺ of a helper index for the inputs, which lie inside its two halves. -/
noncomputable def halfOf (v : HelperIndex w.p Nd C) (s : Bool) : HTag C (Atom w.p Nd C) :=
  .half s (N.enc₁ (N.oldOf v.c) (r₀ C)) v.lam (N.enc₃ v.toHName (r₀ C))

/-- The window of a window index. -/
noncomputable def indexWindow : WIdx w.p Nd C → Finset X
  | .atom a => w.real a
  | .set θ => w.meet θ
  | .base β => w.ground.ztermSet (true, β)
  | .leg d => N.cofactorWindow d
  | .cont c => N.contentWindow c
  | .helper a v => N.helperWindow v a

/-- The space with the symbol `s`: the sum of the spaces `Bl W` over its windows. -/
noncomputable def space (s : Spc w.p) : Keys.Sub X := ⨆ (o) (_ : N.IsIdx s o), Bl (N.indexWindow o)

/-- The set btw(d, d') of atoms, for cofactor indices of opposite sides with different names. It lies inside both halves
and both tags. -/
noncomputable def between (d d' : Leg w.p Nd C) : Finset (Atom w.p Nd C) :=
  Atom.ofTerm (bif d.a then w.zeta₂ N.me d.y.plane (N.enc₂ d'.y) (N.enc₂ d.y) d'.K d.K
    else w.zeta₂ N.me d.y.plane (N.enc₂ d.y) (N.enc₂ d'.y) d.K d'.K) ∪ {.grid d.ϑ, .grid d'.ϑ}

/-- The set ins(d) of atoms, which lies inside the half and the tag of a cofactor index. -/
noncomputable def inside (d : Leg w.p Nd C) : Finset (Atom w.p Nd C) :=
  Atom.ofTerm (w.zeta N.me d.y.plane (N.enc₂ d.y) d.a d.K) ∪ {.grid d.ϑ}

/-- The prestate St(d, o) of Definition 24.52. It is the carrier of the induced term that multiplies a planted table, of
cofactor index `d`, by a table of the other noise factor, of window index `o`. -/
noncomputable def inducedState (d : Leg w.p Nd C) : WIdx w.p Nd C → Triple (Atom w.p Nd C)
  | .base β => .plain (true, β ∪ N.inside d)
  | .leg d' => if d'.y = d.y then d.y.x.prestate {.grid d.ϑ, .grid d'.ϑ} else .plain (true, N.between d d')
  | .helper _ v =>
    if v.c.d.y = d.y then
      N.child (d.y.x.prestate {.grid d.ϑ, .grid v.c.d.ϑ}) (!d.a) v.c.ς
        ⟨v.helper N.me, N.oldOf v.c, w.ground.tagWin N.me (v.helper N.me) v.t false ∪ N.inside d⟩
    else .plain (ZTerm.cut (true, N.between d v.c.d) (w.ground.win N.me v.c.ς))
  | _ => .plain (true, N.inside d)

/-- A space contains the tables that are blind to a superset of one of its windows. -/
theorem Bl_le_space {N : Sys w} {s o} (h : N.IsIdx s o) {T : Finset X} (hT : N.indexWindow o ⊆ T) : Bl T ≤ N.space s :=
  le_iSup₂_of_le o h (Bl_antitone hT)

theorem space_le {N : Sys w} {s} {V : Keys.Sub X} : N.space s ≤ V ↔ ∀ o, N.IsIdx s o → Bl (N.indexWindow o) ≤ V :=
  iSup₂_le_iff

end Sys

/-- A noise product is determined by a frame pair, a track and a few bounded numbers. -/
theorem Plane.exists_injective (p : Consts) (L₀ nI : ℕ) : ∃ f : {π : Plane p // π.Valid L₀ nI} →
    Slot × (Fam p.R × Fin (p.R + 1) × Fin p.nK) × Fin (L₀ + 1) × Fin nI, f.Injective := by
  refine ⟨fun π => (π.1.slot, (π.1.chain, ⟨_, Nat.lt_succ_of_le π.2.pass⟩, ⟨_, π.2.kind⟩),
    ⟨_, Nat.lt_succ_of_le π.2.level⟩, ⟨_, π.2.id⟩), ?_⟩
  rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ e
  simp_all

instance finite_planes (p : Consts) (L₀ nI : ℕ) : Finite {π : Plane p // π.Valid L₀ nI} :=
  let ⟨f, hf⟩ := Plane.exists_injective p L₀ nI
  .of_injective f hf

noncomputable instance (p : Consts) (L₀ nI : ℕ) : Fintype {π : Plane p // π.Valid L₀ nI} := .ofFinite _

/-- The noise specification of a design: its noise products, their frames and helpers, and the seven kinds of spaces. -/
@[reducible] noncomputable def Sys.chart (N : Sys w) : Chart X Frame where
  Plane := N.Planes
  frame l := Lane.frame (l.1.1, l.2)
  helper l e := some (N.me, Lane.helper N.me (l.1.1, l.2) e)
  S := N.space .S
  P := N.space .P
  L l := N.space (.L (l.1.1, l.2))
  C l := N.space (.C (l.1.1, l.2))
  B l := N.space (.B (l.1.1, l.2))
  Q l e := N.space (.Q (l.1.1, l.2) e)
  H g := N.space (.H g)

end Pke.IndependentFactors.Noise
