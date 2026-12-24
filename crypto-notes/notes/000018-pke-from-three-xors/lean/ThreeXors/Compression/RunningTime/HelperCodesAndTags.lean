import ThreeXors.Compression.RunningTime.BindingsAndOptions
import ThreeXors.Compression.RunningTime.ListingFeasibleSets

/-! # Computing with helper codes

Part of Proposition 29.9(b). The literals and window pairs that are made from the helper codes are computable in
polynomial time. The factor cores, base terms and helper tags (Definitions 24.26, 24.28 and 24.34) can be recognized and
listed. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time.UGround

open Finset Pke.Keys Pke.BiasedNoise Pke.IndependentFactors.Noise Unif

variable {α : Type} {e : α → Unif.Tree} {Nd X A : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  [∀ a, Coded (A a)] {w : ∀ a, Ground (Nd a) (C a) (X a) (A a)} (h : UGround e w) {c s : α → Bool} (hc : PTime e c)
  {𝔰 : α → Srt} {η : α → Helper} {g : α → Frame} {x : ∀ a, (C a).Chunk} {l : ∀ a, Lit (Nd a) (C a)}
  {z : ∀ a, (C a).Area → (C a).Chunk} {lam : ∀ a, Finset (A a)} {t : ∀ a, HTag (C a) (A a)}
include h hc

/-! ## The helper codes: literals and sets -/

@[ptime] theorem home (hs : PTime e s) (h𝔰 : PTime e 𝔰) : PTime e fun a => (w a).home (c a) (s a) (𝔰 a) := by
  unfold Ground.home
  ptime
@[ptime] theorem lowLit {j : ∀ a, (C a).Area} (hs : PTime e s) (hη : PTime e η) (hj : PTime e j) (hx : PTime e x) :
    PTime e fun a => (w a).lowLit (c a) (s a) (η a) (j a) (x a) := by
  unfold Ground.lowLit
  ptime
@[ptime] theorem highLit (hs : PTime e s) (hη : PTime e η) (hx : PTime e x) :
    PTime e fun a => (w a).highLit (c a) (s a) (η a) (x a) := by
  have := h.marks
  unfold Ground.highLit
  ptime
@[ptime] theorem ptime_primaryLit (hη : PTime e η) : PTime e fun a => (w a).primaryLit (c a) (η a) := by
  unfold Ground.primaryLit
  ptime
@[ptime] theorem highSet (hs : PTime e s) (hη : PTime e η) (hz : PTime e z) :
    PTime e fun a => (w a).highSet (c a) (s a) (η a) (z a) := h.sys.coded hs (by ptime) hz
omit hc in
@[ptime] theorem coreSet (hlam : PTime e lam) : PTime e fun a => (w a).coreSet (lam a) :=
  h.sys.low.union (h.meet hlam)

/-- The safe literals of a helper can be recognized. -/
@[ptime] theorem calm (hη : PTime e η) (hl : PTime e l) : PDec e fun a => (w a).Calm (c a) (η a) (l a) := by
  have := h.sys.codes.chunk
  have := h.marks
  unfold Ground.Calm
  ptime
@[ptime] theorem baseLit (h𝔰 : PTime e 𝔰) (hl : PTime e l) : PDec e fun a => (w a).BaseLit (c a) (𝔰 a) (l a) := by
  have := h.sys.nodes
  unfold Ground.BaseLit
  ptime

variable [∀ a, DecidableEq (A a)]

/-! ## The window pairs -/

@[ptime] theorem coarse (hη : PTime e η) (hlam : PTime e lam) (hx : PTime e x) :
    PTime e fun a => (w a).coarse (c a) (η a) (lam a) (x a) :=
  .pi_const fun z => by cases z <;> unfold Ground.coarse <;> ptime
@[ptime] theorem tagWin (hη : PTime e η) (ht : PTime e t) : PTime e fun a => (w a).tagWin (c a) (η a) (t a) := by
  have := h.marks
  refine .pi_const fun z => HTag.ptimeCases (f := fun a t => (w a).tagWin (c a) (η a) t z) ht ?_ ?_ ?_ ?_ <;>
    cases z <;> unfold Ground.tagWin <;> ptime

/-- The window pair of an option is computable. -/
@[ptime] theorem win {ς : ∀ a, Opt (C a) (A a)} (hς : PTime e ς) : PTime e fun a => (w a).win (c a) (ς a) := by
  unfold Ground.win
  ptimes

/-! ## Factor cores, helper tags and base terms -/

/-- The factor cores for a helper can be listed, since each has at most three atoms. -/
theorem few_factorCores (hη : PTime e η) : UFew e fun a => (w a).IsLaneCore (c a) (η a) :=
  (h.few_upperNodes 2).ex' (.subsets_const (k := 3) (by ptime) fun p =>
    (card_insert_le ..).trans (Nat.succ_le_succ p.2.card_le))
@[ptime] theorem pdec_isFactorCore (hη : PTime e η) (hlam : PTime e lam) :
    PDec e fun a => (w a).IsLaneCore (c a) (η a) (lam a) := (h.few_factorCores hc hη).dec hlam

/-- The factor cores for all helpers together can be listed. -/
theorem few_all_factorCores : UFew e fun a lam => ∃ η, (w a).IsLaneCore (c a) η lam :=
  .anyConst fun η => h.few_factorCores hc (.const η)

@[ptime] theorem pdec_isHelperTag (hη : PTime e η) (hg : PTime e g) (ht : PTime e t) :
    PDec e fun a => (w a).IsHTag (c a) (η a) (g a) (t a) := by
  unfold Ground.IsHTag
  ptimes

/-- The helper tags for all helpers and frames can be listed, by going through the arguments of each form. -/
theorem few_all_helperTags : UFew e fun a t => ∃ η g, (w a).IsHTag (c a) η g t := by
  have chunks := UFew.univ h.sys.codes.chunk
  have pair := (h.few_all_factorCores hc).prod chunks
  refine ((h.few_outputGrids (c := fun a => !c a) (by ptime)).sum (((UFew.univ (.const Helper)).prod pair).sum
    ((UFew.univ (.const Bool)).prod (chunks.prod pair)))).option.of_range
      (f := fun _ o => o.elim HTag.none (Sum.elim .final (Sum.elim (fun x => .coarse x.1 x.2.1 x.2.2)
        fun x => .half x.1 x.2.1 x.2.2.1 x.2.2.2))) (by ptime) (by ptime) ?_
  rintro a (_ | φ | ⟨η, lam, x⟩ | ⟨s, x, lam, x'⟩) ⟨_, _, ht⟩
  exacts [⟨none, nofun, rfl⟩, ⟨some (.inl φ), by rintro _ ⟨⟩; exact ht.2, rfl⟩,
    ⟨some (.inr (.inl (η, lam, x))), by rintro _ ⟨⟩; exact ⟨trivial, ⟨_, ht.2.2⟩, trivial⟩, rfl⟩,
    ⟨some (.inr (.inr (s, x, lam, x'))), by rintro _ ⟨⟩; exact ⟨trivial, trivial, ⟨_, ht.2⟩, trivial⟩, rfl⟩]

/-- The helper tags for one helper and one frame can be listed. -/
theorem few_helperTags (hη : PTime e η) (hg : PTime e g) : UFew e fun a => (w a).IsHTag (c a) (η a) (g a) :=
  (h.few_all_helperTags hc).of_imp (by ptime) fun _ _ ht => ⟨_, _, ht⟩

/-- The base terms of a sort can be listed, as the subsets of two output grids and a short term of base literals. -/
theorem few_baseTerms (h𝔰 : PTime e 𝔰) : UFew e fun a => (w a).IsBase (c a) (𝔰 a) :=
  let ⟨k, le⟩ := h.bound
  (((h.few_sets_of_outputGrids (c := fun a => !c a) (by ptime) 2).prod
    (h.few_consistentTerms (P := fun a => (w a).BaseLit (c a) (𝔰 a)) (by ptime) h.nB fun a => (le a).2.1)).ex'
      (R := fun _ q β => β ⊆ q.1 ∪ q.2) (.subsets_const (k := 2 + k) (by ptime) fun p =>
        (card_union_le ..).trans (add_le_add p.2.1.card_le (p.2.2.card_le.trans (le _).2.1)))).congr
    fun _ _ => ⟨fun ⟨F, T, sub, good⟩ => ⟨(F, T), good, sub⟩, fun ⟨q, good, sub⟩ => ⟨q.1, q.2, sub, good⟩⟩
@[ptime] theorem isBase (h𝔰 : PTime e 𝔰) (hlam : PTime e lam) : PDec e fun a => (w a).IsBase (c a) (𝔰 a) (lam a) :=
  (h.few_baseTerms hc h𝔰).dec hlam

end Pke.IndependentFactors.Time.UGround
