import ThreeXors.Compression.NoiseSpaces.SetsOfMoves
import ThreeXors.Compression.RunningTime.HelperCodesAndTags
import Foundations.Bits.Renaming
import Foundations.Bits.Strings
import Foundations.PolyTime.Calculus.Tactic
import Foundations.Prob.Hiding
import Foundations.Prob.Plant

/-! # Computing states and moves

Part of Proposition 29.9(b), for the objects of Sections 24.6 and 24.7. For a computable base datum, the coarse windows,
options, residues and states can be listed in polynomial time, and the parts and the set of a move can be computed. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Pke.BiasedNoise Pke.IndependentFactors.Noise Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X A : α → Type} {C : α → Codes}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (A a)] [∀ a, DecidableEq (A a)] {w : ∀ a, Ground (Nd a) (C a) (X a) (A a)}

/-- The base datum `b a` (Definition 24.24) is computed from the input `e a` in polynomial time: its sheet is found, and
its families 𝔎 and 𝔓 are listed. -/
structure UBase (e : α → Unif.Tree) (b : ∀ a, Base (w a)) : Prop where
  ground : UGround e w
  /-- The sheet. -/
  me : PTime e fun a => (b a).me
  /-- The family 𝔎. -/
  KK : UFew e fun a K => K ∈ (b a).KK
  /-- The family 𝔓. -/
  PP : UFew e fun a P => P ∈ (b a).PP

/-- A computable base datum whose map enc₁, which gives names to the zone terms, is computable too. -/
structure UDatum (e : α → Unif.Tree) (p : ∀ a, Datum (w a)) : Prop where
  base : UBase e fun a => (p a).toBase
  enc₁ : PTime (ext e fun a => ZTerm (A a)) fun q => (p q.1).enc₁ q.2

attribute [ptime] UBase.me UDatum.base

variable {g : α → Frame} {σ : α → Slot} {s : α → Bool} {W : ∀ a, WindowPair (A a)} {ς : ∀ a, Opt (C a) (A a)}
  {F : ∀ a, Binding (A a)} {o : ∀ a, Option (Binding (A a))} {Y : ∀ a, Triple (A a)} {η : α → Helper}
  {om : ∀ a, ZTerm (A a)}

namespace UBase

variable {b : ∀ a, Base (w a)} (h : UBase e b)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UBase e' fun a => b (φ a) :=
  ⟨h.ground.pull φ hφ, h.me.pull φ hφ, h.KK.pull φ hφ, h.PP.pull φ hφ⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UBase (ext e ι) fun p => b p.1 := h.pull _ ptree_ext

/-- Membership in the family 𝔎 can be decided. -/
@[ptime] theorem mem_KK {K : ∀ a, Finset (A a)} (hK : PTime e K) : PDec e fun a => K a ∈ (b a).KK := h.KK.dec hK

/-- Membership in the family 𝔓 can be decided. -/
@[ptime] theorem mem_PP {P : ∀ a, Finset (A a)} (hP : PTime e P) : PDec e fun a => P a ∈ (b a).PP := h.PP.dec hP

@[ptime] theorem isOpt (hg : PTime e g) (hς : PTime e ς) : PDec e fun a => (b a).IsOpt (g a) (ς a) := by
  have := h.ground
  unfold Base.IsOpt
  ptimes

/-- The options for all frames together can be listed, by going through the arguments of each of their three forms. -/
theorem few_all_options : UFew e fun a ς => ∃ g, (b a).IsOpt g ς := by
  have hw := h.ground
  refine ((hw.few_outputGrids (c := fun a => !(b a).me) (by ptime)).sum (h.KK.sum ((UFew.univ (.const Helper)).prod
    (hw.few_zoneTerms.prod ((hw.few_all_factorCores h.me).prod (.univ hw.sys.codes.chunk)))))).of_range
      (f := fun _ => Sum.elim .final (Sum.elim .extra fun x => .helper x.1 x.2.1 x.2.2.1 x.2.2.2)) (by ptime)
      (by ptime) ?_
  rintro a (φ | K | ⟨η, om, lam, x⟩) ⟨_, hg⟩
  exacts [⟨.inl φ, hg, rfl⟩, ⟨.inr (.inl K), hg.2, rfl⟩,
    ⟨.inr (.inr (η, om, lam, x)), ⟨trivial, hg.2.1, ⟨_, hg.2.2⟩, trivial⟩, rfl⟩]

/-- The options for one frame can be listed. -/
theorem few_options (hg : PTime e g) : UFew e fun a => (b a).IsOpt (g a) :=
  h.few_all_options.of_imp (by ptime) fun _ _ hς => ⟨_, hς⟩

/-- The coarse windows of a frame can be listed. -/
theorem few_coarseWindows (hg : PTime e g) : UFew e fun a => (b a).IsWin (g a) := by
  have hw := h.ground
  refine .or ((hw.few_outputGrids (by ptime)).image (by ptime)) (.or (h.KK.ex (.cond (by ptime) (.eq (by ptime))))
    (.anyConst fun η => ((hw.few_factorCores h.me (.const η)).ex (R := fun a lam W => ∃ x, g a = some ((b a).me, η) ∧
      W = (w a).coarse (b a).me η lam x) (.any hw.weaken.sys.codes.chunk (.cond (by ptime) (.eq (by ptime))))).congr
        (by simp)))

/-- So can the coarse windows of all the helpers of one side. -/
theorem few_sideWindows (hs : PTime e s) : UFew e fun a => (b a).SideWin (s a) :=
  .anyConst fun η => .cond (by ptime) (h.few_coarseWindows (g := fun a => some ((b a).me, η)) (by ptime)).restrict

/-- So can the windows that cut a prestate on one side: the coarse windows of the frame if this side is free, and only
the empty one if it is bound. -/
theorem few_cuttingWindows (hg : PTime e g) (ho : PTime e o) : UFew e fun a => (b a).Cuts (g a) (o a) :=
  .or (.cond (by ptime) (h.few_coarseWindows hg).restrict) (.cond (by ptime) (.eq (by ptime)))

end UBase

omit [∀ a, DecidableEq (A a)] in
@[ptime] theorem pdec_sameZoneTerm (hF : PTime e F) (hς : PTime e ς) :
    PDec e fun a => Datum.SameZoneTerm (F a) (ς a) := by
  pcases hς
  exacts [(PDec.const False).congr fun _ => by simp [Datum.SameZoneTerm],
    (PDec.const False).congr fun _ => by simp [Datum.SameZoneTerm],
    (PDec.congr (p := fun q => q.1.2.2.1 = (F q.1.1).om) (by ptime) fun _ => by simp [Datum.SameZoneTerm])]

namespace UDatum

variable {p : ∀ a, Datum (w a)} (h : UDatum e p)
include h

theorem ground : UGround e w := h.base.ground
theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UDatum e' fun a => p (φ a) :=
  ⟨h.base.pull φ hφ, h.enc₁.pull _ (hφ.ext_map _)⟩
theorem weaken {ι : α → Type} [∀ a, Coded (ι a)] : UDatum (ext e ι) fun q => p q.1 := h.pull _ ptree_ext

/-! ## The sets and the residues -/

@[ptime] theorem ptime_enc₁ (hom : PTime e om) : PTime e fun a => (p a).enc₁ (om a) :=
  PTime.subst (f := fun a => (p a).enc₁) h.enc₁ hom

/-- The set X(h, ω) that the code of a helper gives to the name of a zone term is computable. -/
@[ptime] theorem named (hη : PTime e η) (hom : PTime e om) : PTime e fun a => (p a).named (η a) (om a) := by
  have := h.ground
  unfold Datum.named
  ptime [USystem.coded]
@[ptime] theorem ptime_bindingSet (ho : PTime e o) : PTime e fun a => (p a).bindingSet (o a) := by
  have := h.ground
  refine .optionCases (f := fun a => (p a).bindingSet) ho ?_ ?_ <;> unfold Datum.bindingSet <;> ptime
@[ptime] theorem ptime_stateSet (hY : PTime e Y) : PTime e fun a => (p a).stateSet (Y a) := by
  have := h.ground
  unfold Datum.stateSet
  ptime
@[ptime] theorem ptime_residueAtChunk {j : ∀ a, (C a).Area} {x : ∀ a, (C a).Chunk} (hF : PTime e F) (hj : PTime e j)
    (hx : PTime e x) : PTime e fun a => (p a).residueAtChunk (F a) (j a) (x a) := by
  have := h.ground
  unfold Datum.residueAtChunk
  ptime
@[ptime] theorem ptime_residueAtGrid {φ : ∀ a, A a} (hF : PTime e F) (hφ : PTime e φ) :
    PTime e fun a => (p a).residueAtGrid (F a) (φ a) := by
  have := h.ground
  have := h.ground.marks
  unfold Datum.residueAtGrid
  ptime

/-- The residues of a binding can be listed. -/
theorem few_residues (hF : PTime e F) : UFew e fun a => (p a).IsRem (F a) :=
  have hw := h.ground
  .or (.any hw.sys.codes.area (.any hw.weaken.sys.codes.chunk (.cond (by ptime) (.eq (by ptime)))))
    ((hw.few_outputGrids (by ptime)).image (by ptime))

/-! ## The states -/

/-- The states can be recognized, because (Nesting), (Cuts) and (Residues) quantify only over sets that can be
listed. -/
@[ptime] theorem isState (hσ : PTime e σ) (hY : PTime e Y) : PDec e fun a => (p a).IsState (σ a) (Y a) := by
  have := h.ground
  have nesting : PDec e fun a => ∀ s F, (Y a).F s = some F → σ a s = some ((p a).me, F.h) ∧ F.h.1.2 = s ∧
      (w a).Feasible F.om.2 ∧ (w a).ztermSet (Y a).O ⊆ (w a).ztermSet F.om :=
    .all (.const _) ((UFew.ofOption (by ptime)).ball (by ptime))
  have cuts : PDec e fun a => ∀ s W, (p a).Cuts (σ a s) ((Y a).F s) W → ∀ W', (p a).Cuts (σ a !s) ((Y a).F !s) W' →
      (w a).Feasible ((Y a).O.2 ∪ W (Y a).O.1 ∪ W' (Y a).O.1) :=
    .all (.const _) ((h.base.weaken.few_cuttingWindows (by ptime) (by ptime)).ball
      ((h.base.weaken.weaken.few_cuttingWindows (by ptime) (by ptime)).ball (by ptime)))
  have remainders : PDec e fun a => ∀ s F, (Y a).F s = some F → ∀ ξ, (p a).IsRem F ξ →
      ∀ W, (p a).Cuts (σ a !s) ((Y a).F !s) W → ∀ W', (p a).SideWin (!s) W' →
      (w a).Feasible (ξ.2 ∪ W false ∪ W' false) :=
    .all (.const _) ((UFew.ofOption (by ptime)).ball ((h.weaken.weaken.few_residues .var).ball
      ((h.base.weaken.weaken.weaken.few_cuttingWindows (by ptime) (by ptime)).ball
        ((h.base.weaken.weaken.weaken.weaken.few_sideWindows (by ptime)).ball (by ptime)))))
  exact (nesting.and (cuts.and remainders)).congr fun _ =>
    ⟨fun y => ⟨y.1, fun s W hW W' => y.2 s W W' hW, fun s F hF ξ hξ W hW W' => y.3 s F ξ W W' hF hξ hW⟩,
      fun y => ⟨y.1, fun s W W' hW => y.2.1 s W hW W', fun s F ξ W W' hF hξ hW => y.2.2 s F hF ξ hξ W hW W'⟩⟩

/-- The states of all frame pairs can be listed, because the zone terms and sets of atoms in a state are feasible. -/
theorem few_all_states : UFew e fun a (q : Slot × Triple (A a)) => (p a).IsState q.1 q.2 := by
  have hw := h.ground
  have side := (((UFew.univ (.const Helper)).prod (hw.few_zoneTerms.prod hw.few_feasible)).image
    (f := fun _ x => Binding.mk x.1 x.2.1 x.2.2) (by ptime)).option
  refine ((UFew.univ (.const Slot)).prod (hw.few_zoneTerms.prod (.piConst fun _ : Bool => side))).of_range
    (f := fun _ x => (x.1, Triple.mk x.2.1 x.2.2)) (by ptime) (by ptime) ?_
  rintro a ⟨g, O, F⟩ hY
  refine ⟨(g, O, F), ⟨trivial, hY.feasible, fun s b hb => ?_⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := (w a).exists_terminal !(p a).me
  obtain ⟨_, hW⟩ := Base.exists_isWin (b := (p a).toBase) (g !s)
  exact ⟨(b.h, b.om, b.rest), ⟨trivial, (hY.nesting s b hb).2.2.1, (hY.feasible_residue hb (.final φ hφ) hW).mono
    (subset_union_right.trans subset_union_left)⟩, rfl⟩

/-- The states of one frame pair can be listed. -/
theorem few_states (hσ : PTime e σ) : UFew e fun a => (p a).IsState (σ a) :=
  (h.few_all_states.of_range (f := fun _ q => q.2) (by ptime) (by ptime) fun a Y hY => ⟨(σ a, Y), hY, rfl⟩)

/-! ## The moves -/

variable (hY : PTime e Y) (hs : PTime e s) (hς : PTime e ς)
include hY hs hς

@[ptime] theorem ptime_oldPart : PTime e fun a => (p a).oldPart (Y a) (s a) (ς a) := by
  have := h.ground
  have := h.ground.marks
  unfold Datum.oldPart
  ptimes
@[ptime] theorem ptime_keptPart : PTime e fun a => (p a).keptPart (Y a) (s a) (ς a) := by
  have := h.ground
  unfold Datum.keptPart
  ptime

/-- The extra set of a move is computable. -/
@[ptime] theorem extra : PTime e fun a => (p a).extra (Y a) (s a) (ς a) := by
  have := h.ground
  unfold Datum.extra
  ptime
@[ptime] theorem ptime_moveSet : PTime e fun a => (p a).moveSet (Y a) (s a) (ς a) := by
  have := h.ground
  unfold Datum.moveSet
  ptime
end UDatum

end Pke.IndependentFactors.Time
