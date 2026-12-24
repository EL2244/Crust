import ThreeXors.Compression.NoiseSpaces.FeasibilityOfParts
import ThreeXors.Compression.NoiseSpaces.TermsInHalves
import ThreeXors.Compression.RunningTime.CodingNoiseIndices
import ThreeXors.Compression.RunningTime.ColoredSetSystems
import ThreeXors.Compression.RunningTime.StatesAndMoves
import Foundations.PolyTime.Calculus.Tactic

/-! # Listing the indices of a noise design

Part of Proposition 29.9(b), for the objects of Definition 24.43 and Construction 24.46. Each kind of index is a tuple
of earlier ones, so they can be listed in turn: noise products, names, cofactor indices, factor contents, helper names
and helper indices. This gives the window indices of every space (`USized.fewIdx`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Pke.IndependentFactors.Noise Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  {w : ∀ a, World (Nd a) (C a) (X a)} {c s : α → Bool}

/-! ## Noise products and their indices -/

namespace UConsts
variable {p : α → Consts} (h : UConsts e p) {L₀ nI : α → ℕ} (hL : PTime e L₀) (hI : PTime e nI)
include h hL hI

@[ptime] theorem pdec_validProduct {π : ∀ a, Plane (p a)} (hπ : PTime e π) :
    PDec e fun a => (π a).Valid (L₀ a) (nI a) :=
  PDec.congr (p := fun a => (π a).level ≤ L₀ a ∧ (π a).pass ≤ (p a).R ∧ (π a).kind < (p a).nK ∧ (π a).id < nI a)
    (by ptime) fun _ => ⟨fun v => ⟨v.1, v.2, v.3, v.4⟩, fun v => ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩⟩

/-- The noise products with levels up to `L₀` and `nI` reference labels can be listed. -/
theorem few_validProducts : UFew e fun a (π : Plane (p a)) => π.Valid (L₀ a) (nI a) :=
  .of_imp (Q := fun a π => ∃ f g, ∃ l, l ≤ L₀ a ∧ ∃ i, i ≤ (p a).R ∧ ∃ k, k < (p a).nK ∧ ∃ n, n < nI a ∧
    π = ⟨f, l, i, g, k, n⟩) (by ptime) (by ptime) fun _ _ v => ⟨_, _, _, v.1, _, v.2, _, v.3, _, v.4, rfl⟩

end UConsts

variable {π : ∀ a, Plane (w a).p} {l : ∀ a, Lane (w a).p} {z z' : ∀ a, (C a).Area → (C a).Chunk}
  {K K' : ∀ a, Finset (Lit (Nd a) (C a))} {ϑ : ∀ a, (w a).Gr} {x : ∀ a, Noise.Cont (w a).p (Nd a) (C a)}

namespace UWorld
variable (h : UWorld e w)

section Plane
variable (hc : PTime e c) (hπ : PTime e π)
include h hc hπ

/-- The region code of a noise product is computable. -/
@[ptime] theorem code : PTime e fun a => (w a).code (c a) (π a) := by
  unfold World.code
  ptime

/-- The term ζ_a(z, K) is computable. -/
@[ptime] theorem zeta (hz : PTime e z) (hs : PTime e s) (hK : PTime e K) :
    PTime e fun a => (w a).zeta (c a) (π a) (z a) (s a) (K a) := by
  have := h.marks
  unfold World.zeta
  ptime

/-- It can be decided whether a grid fits the reference label of a noise product. -/
@[ptime] theorem fitsPlane (hϑ : PTime e ϑ) : PDec e fun a => (w a).FitsPlane (c a) (π a) (ϑ a) := by
  unfold World.FitsPlane
  ptime
@[ptime] theorem cellOf : PTime e fun a => (w a).cellOf (c a) (π a) := by
  unfold World.cellOf
  ptime
@[ptime] theorem coreLit {l : ∀ a, Lit (Nd a) (C a)} (hs : PTime e s) (hl : PTime e l) :
    PDec e fun a => (w a).CoreLit (c a) (π a) (s a) (l a) := by
  unfold World.CoreLit
  ptime

/-- The cores of a noise factor can be listed, since each has at most n_c literals. -/
theorem few_isCore (hs : PTime e s) : UFew e fun a => (w a).IsCore (c a) (π a) (s a) :=
  let ⟨_, le⟩ := h.consts.exists_le (·.nC)
  few_fresh h.palette.lits (by ptime) h.consts.nC le
@[ptime] theorem isCore (hs : PTime e s) (hK : PTime e K) : PDec e fun a => (w a).IsCore (c a) (π a) (s a) (K a) :=
  (h.few_isCore hc hπ hs).dec hK

/-- The half of the set of a core that a name and a side select is computable. -/
@[ptime] theorem half [∀ a, DecidableEq (X a)] (hz : PTime e z) (hs : PTime e s) (hK : PTime e K) :
    PTime e fun a => (w a).half (c a) (π a) (z a) (s a) (K a) :=
  (h.sys.meet hK).inter (h.sys.coded hs (h.code hc hπ) hz)
end Plane

variable [∀ a, DecidableEq (X a)] {p : ∀ a, Datum (w a).ground} (hp : UDatum e p)
include h hp

/-- The set of a carrier is computable. -/
@[ptime] theorem cset (hx : PTime e x) : PTime e fun a => (p a).cset (x a) := by
  unfold Datum.cset
  ptimes

/-- The window of a main cofactor is computable from its carrier, its half and its tag. -/
@[ptime] theorem leg {H : ∀ a, Finset (X a)} (hx : PTime e x) (hH : PTime e H) (hϑ : PTime e ϑ) :
    PTime e fun a => (p a).leg (x a) (H a) (ϑ a) := by
  unfold Datum.leg
  ptimes
@[ptime] theorem pdec_isCarrier (hπ : PTime e π) (hx : PTime e x) : PDec e fun a => (p a).IsCarrier (π a) (x a) := by
  unfold Datum.IsCarrier
  ptimes

/-- The carriers of a noise product can be listed, since they are states or grids of term width wt. -/
theorem few_carriers (hπ : PTime e π) : UFew e fun a => (p a).IsCarrier (π a) := by
  refine ((hp.few_states (Plane.ptime_slot hπ)).sum (h.palette.few_grids hp.base.me)).of_range
    (f := fun _ => Sum.elim .state .win) (by ptime) (by ptime) ?_
  rintro a (Y | x) v
  exacts [⟨.inl Y, v.2, rfl⟩, ⟨.inr x, v.1.valid_wt, rfl⟩]

end UWorld

variable [∀ a, DecidableEq (X a)]

/-- A noise design, apart from its maps enc₂ and enc₃, is computed from the input `e a` in polynomial time. This covers
the configuration, the base datum, the bound on the levels and the sizes of the index sets. -/
structure USized (e : α → Unif.Tree) (G : ∀ a, Sized (w a)) : Prop where
  world : UWorld e w
  datum : UDatum e fun a => (G a).toDatum
  L₀ : PTime e fun a => (G a).L₀
  nLeg : PTime e fun a => (G a).nLeg
  nH : PTime e fun a => (G a).nH

attribute [ptime] USized.datum USized.L₀ USized.nLeg USized.nH

namespace USized
variable {G : ∀ a, Sized (w a)} (h : USized e G) {y : ∀ a, Name (w a).p (Nd a) (C a)}
  {d : ∀ a, Leg (w a).p (Nd a) (C a)} {k : ∀ a, LCont (w a).p (Nd a) (C a)} {v : ∀ a, HName (w a).p (Nd a) (C a)}
  {u : ∀ a, HelperIndex (w a).p (Nd a) (C a)} {Z : ∀ a, Spc (w a).p} {o : ∀ a, WIdx (w a).p (Nd a) (C a)}
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USized e' fun a => G (φ a) :=
  ⟨h.world.pull φ hφ, h.datum.pull φ hφ, h.L₀.pull φ hφ, h.nLeg.pull φ hφ, h.nH.pull φ hφ⟩

/-- The sheet of the design is computable. -/
theorem me : PTime e fun a => (G a).me := h.datum.base.me

/-- The noise products of the design can be listed. -/
theorem few_noiseProducts : UFew e fun a (π : Plane (w a).p) => π.Valid (G a).L₀ (w a).L.nI :=
  h.world.consts.few_validProducts h.L₀ h.world.palette.nI

/-- The same, for the type of these noise products. -/
theorem planes : Listed e fun a => (G a).Planes := h.few_noiseProducts.listed

/-- The names can be listed. Each consists of a noise product, a carrier and an index. -/
theorem few_productNames : UFew e fun a => (G a).IsName :=
  UFew.congr (P := fun a y => ∃ π : Plane (w a).p, π.Valid (G a).L₀ (w a).L.nI ∧ ∃ x, (G a).IsCarrier π x ∧
      ∃ j, j < (G a).nLeg ∧ y = ⟨π, x, j⟩)
    (h.few_noiseProducts.ex ((h.world.weaken.few_carriers h.datum.weaken .var).ex (by ptime))) fun _ _ =>
    ⟨fun hy => ⟨_, hy.plane, _, hy.cont, _, hy.lt, rfl⟩, fun ⟨_, hπ, _, hx, _, hj, eq⟩ => eq ▸ ⟨hπ, hx, hj⟩⟩
@[ptime] theorem isName (hy : PTime e y) : PDec e fun a => (G a).IsName (y a) := h.few_productNames.dec hy

/-- The cofactor indices can be listed. Each consists of a name, a side, a core and a tag. -/
theorem few_cofactorIndices : UFew e fun a => (G a).IsLeg :=
  have hw := h.world
  UFew.congr (P := fun a d => ∃ y, (G a).IsName y ∧ ∃ s K, (w a).IsCore (G a).me y.plane s K ∧
      ∃ ϑ, (w a).L.TagOf (G a).me y.plane.chain ϑ ∧ (w a).FitsPlane (G a).me y.plane ϑ ∧ d = ⟨y, s, K, ϑ⟩)
    (h.few_productNames.ex (.any (.const _) ((hw.weaken.weaken.few_isCore (by ptime) (by ptime) .var).ex
      ((hw.weaken.weaken.weaken.palette.few_trackTags (by ptime) (by ptime)).ex (by ptime))))) fun _ _ =>
    ⟨fun hd => ⟨_, hd.name, _, _, hd.core, _, hd.tag, hd.fits, rfl⟩,
      fun ⟨_, hy, _, _, hK, _, hϑ, fits, eq⟩ => eq ▸ ⟨hy, hK, hϑ, fits⟩⟩
@[ptime] theorem pdec_isCofactorIndex (hd : PTime e d) : PDec e fun a => (G a).IsLeg (d a) :=
  h.few_cofactorIndices.dec hd

/-- The factor contents can be listed. Each consists of a cofactor index and an option. -/
theorem few_factorContents : UFew e fun a => (G a).IsFactorContent :=
  UFew.congr (P := fun a k => ∃ d, (G a).IsLeg d ∧ ∃ ς, (G a).IsOpt d.lane.frame ς ∧ k = ⟨d, ς⟩)
    (h.few_cofactorIndices.ex (.image (h.datum.base.weaken.few_options (by ptime)) (by ptime))) fun _ _ =>
    ⟨fun hk => ⟨_, hk.leg, _, hk.opt, rfl⟩, fun ⟨_, hd, _, hς, eq⟩ => eq ▸ ⟨hd, hς⟩⟩
@[ptime] theorem pdec_isFactorContent (hk : PTime e k) : PDec e fun a => (G a).IsFactorContent (k a) :=
  h.few_factorContents.dec hk

/-- The helper names can be listed. Each consists of a factor content, a helper tag, a mode and an index. -/
theorem few_helperNames : UFew e fun a => (G a).IsHName :=
  UFew.congr (P := fun a v => ∃ k, (G a).IsFactorContent k ∧ ∃ s t,
      (w a).ground.IsHTag (G a).me (k.lane.helper (G a).me s) k.lane.frame t ∧ ∃ j, j < (G a).nH s ∧ v = ⟨k, t, s, j⟩)
    (h.few_factorContents.ex (.any (.const _)
      ((h.world.ground.weaken.weaken.few_helperTags (by ptime) (by ptime) (by ptime)).ex (by ptime)))) fun _ _ =>
    ⟨fun hv => ⟨_, hv.cont, _, _, hv.tag, _, hv.lt, rfl⟩, fun ⟨_, hk, _, _, ht, _, hj, eq⟩ => eq ▸ ⟨hk, ht, hj⟩⟩

/-- The helper indices can be listed. Each consists of a helper name and a factor core. -/
theorem fewHCell : UFew e fun a => (G a).IsHelperIndex :=
  UFew.congr (P := fun a u => ∃ v, (G a).IsHName v ∧
      ∃ lam, (w a).ground.IsLaneCore (G a).me (v.helper (G a).me) lam ∧ u = ⟨v, lam⟩)
    (h.few_helperNames.ex (.image (h.world.ground.weaken.few_factorCores (by ptime) (by ptime)) (by ptime))) fun _ _ =>
    ⟨fun hu => ⟨_, hu.toIsHName, _, hu.core, rfl⟩, fun ⟨_, hv, _, hlam, eq⟩ => eq ▸ ⟨hv, hlam⟩⟩
@[ptime] theorem pdec_isHelperIndex (hu : PTime e u) : PDec e fun a => (G a).IsHelperIndex (u a) := h.fewHCell.dec hu

/-- The old part of a factor content is computable. -/
@[ptime] theorem oldOf (hk : PTime e k) : PTime e fun a => (G a).oldOf (k a) := by
  unfold Sized.oldOf
  ptime
@[ptime] theorem pdec_isWindowIndex (hZ : PTime e Z) (ho : PTime e o) : PDec e fun a => (G a).IsIdx (Z a) (o a) := by
  have := h.world.ground
  unfold Sized.IsIdx
  pcases ho <;> pcases <;> ptime

/-- The window indices of each space can be listed. They are among the output grids, feasible sets, cofactor indices,
factor contents and helper indices. -/
theorem fewIdx (hZ : PTime e Z) : UFew e fun a => (G a).IsIdx (Z a) := by
  have hw := h.world.ground
  refine .of_imp (Q := fun a o => (∃ c ψ, (w a).ground.Terminal c ψ ∧ o = .atom ψ) ∨
    (∃ θ, (w a).ground.Feasible θ ∧ (o = .set θ ∨ o = .base θ)) ∨ (∃ d, (G a).IsLeg d ∧ o = .leg d) ∨
    (∃ k, (G a).IsFactorContent k ∧ o = .cont k) ∨ ∃ u, (G a).IsHelperIndex u ∧ ∃ s, o = .helper s u)
    (.or (.anyConst fun c => (hw.terminal c).image (by ptime)) <| .or (hw.few_feasible.ex (by ptime)) <|
      .or (h.few_cofactorIndices.image (by ptime)) <|
      .or (h.few_factorContents.image (by ptime)) (h.fewHCell.ex (by ptime)))
    (by ptime) fun a o hs => ?_
  generalize Z a = s at hs
  cases s <;> cases o <;> try exact hs.elim
  exacts [.inl ⟨_, _, hs, rfl⟩, .inr (.inl ⟨_, (G a).feasible_of_mem_PP hs, .inl rfl⟩),
    .inr (.inr (.inl ⟨_, hs.1, rfl⟩)), .inr (.inr (.inr (.inl ⟨_, hs.1, rfl⟩))),
    .inr (.inl ⟨_, Ground.IsBase.feasible hs, .inr rfl⟩), .inr (.inr (.inr (.inr ⟨_, hs.2.1, _, rfl⟩))),
    .inr (.inr (.inr (.inr ⟨_, hs.2.1, _, rfl⟩))), .inl ⟨_, _, hs, rfl⟩, .inr (.inr (.inr (.inr ⟨_, hs.2.1, _, rfl⟩)))]

end USized

end Pke.IndependentFactors.Time
