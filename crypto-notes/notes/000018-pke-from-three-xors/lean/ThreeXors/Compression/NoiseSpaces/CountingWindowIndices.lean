import ThreeXors.Compression.NoiseSpaces.CountingGridsAndAssignments
import ThreeXors.Compression.NoiseSpaces.CountingStatesAndOptions
import ThreeXors.Compression.NoiseSpaces.WindowsAndSpaces

/-! # Counting the windows

A form of Lemma 24.57(a)–(d). The number of noise products, which determines the bias, is a constant times the number of
levels times the number of reference labels. The number of windows, which bounds the dimensions, is 2^O(u), because
every window index is a tuple of bounded length (`indices`).

`CardLe (2 ^ u) α e` says that `α` has exponent `e`, that is, at most 2^(e u) elements. The theorems of `World.Small`
are named after what they count. -/

open scoped Classical

noncomputable section

namespace Pke

/-- The subsets with at most `m` elements of a set of exponent `a` have exponent `(a + 1) * m`. -/
theorem CardLe.subsets {α : Type} {U a : ℕ} {P : α → Prop} (h : CardLe U {x // P x} a) (m : ℕ) :
    CardLe U {θ : Finset α // (∀ x ∈ θ, P x) ∧ θ.card ≤ m} ((a + 1) * m) :=
  have s : AtMost {x | P x} (U ^ a) := ⟨h.finite, h.le⟩
  (s.subsets_pow h.two_le m).cardLe h.two_le

namespace IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] {w : World Nd C X}

/-- The paper's Q, the exponent of the feasible sets. The number `k` is the exponent of the bipartitions. -/
def expQ (p : Consts) (nP k : ℕ) : ℕ := (p.Q₀ (k + 4) + 3) * (nP + 2 * p.nB + 24 + 2 * p.n₁)

/-- The bound p₁ on the number of noise products, if the levels go up to `L₀` and there are `nI` reference labels. -/
def planeBound (p : Consts) (L₀ nI : ℕ) : ℕ := 3249 * (Fintype.card (Fam p.R) * (p.R + 1) * p.nK) * (L₀ + 1) * nI

/-- Q is large enough to absorb the small constants in the exponents below. -/
theorem le_expQ (p : Consts) (nP k : ℕ) : 60 ≤ expQ p nP k :=
  le_trans (by have := p.le_nB; omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Q bounds the exponent of the grids. -/
theorem Q₀_le_expQ (p : Consts) (nP k : ℕ) : p.Q₀ (k + 4) ≤ expQ p nP k :=
  le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

/-- Q bounds the exponent of the short terms. -/
theorem mul_le_expQ (p : Consts) (nP k : ℕ) {m : ℕ} (h : m ≤ p.nS) : (k + 4) * m ≤ expQ p nP k :=
  Nat.mul_le_mul (by unfold Consts.Q₀; omega) (by unfold Consts.n₁; omega)

/-- Lemma 24.57(a): there are at most p₁ noise products. -/
theorem card_planes_le (p : Consts) (L₀ nI : ℕ) : Nat.card {π : Plane p // π.Valid L₀ nI} ≤ planeBound p L₀ nI := by
  obtain ⟨f, hf⟩ := Plane.exists_injective p L₀ nI
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  simp only [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Slot), card_slot, planeBound,
    Nat.card_eq_fintype_card (α := Fam p.R), mul_assoc]

/-- There are at most 2R + 6 tracks. -/
theorem card_fam_le (R : ℕ) : Fintype.card (Fam R) ≤ 2 * R + 6 := by
  refine (Fintype.card_le_of_surjective (α := Option (Option (Option (Fin (R + 1)) × Bool)))
    (fun | none => .inp | some none => .item | some (some (none, p)) => .gate p | some (some (some j, p)) => .tree j p)
    (fun | .inp => ⟨none, rfl⟩ | .item => ⟨some none, rfl⟩ | .gate p => ⟨some (some (none, p)), rfl⟩
         | .tree j p => ⟨some (some (some j, p)), rfl⟩)).trans ?_
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The configuration is small for `(L₀, u)` (a form of Definition 24.55): the index sets of the signature, the nodes,
the constants and the number of noise factors are bounded by 2^u, except that the bipartitions have exponent `k`. -/
structure World.Small (w : World Nd C X) (L₀ k u : ℕ) : Prop where
  codes : C.Small (2 ^ u) k u
  nodes : Nat.card Nd ≤ 2 ^ u
  consts : 3249 * (w.p.R + 1) ≤ 2 ^ u
  planes : 2 * planeBound w.p L₀ w.L.nI ≤ 2 ^ u

/-- The exponent Q of the feasible sets of a configuration. -/
abbrev World.Q (w : World Nd C X) (k : ℕ) : ℕ := expQ w.p w.nP k

omit [Fintype X] [DecidableEq X] in
/-- Every configuration is small if `u` is large enough. This is used to show that the sets below are finite. -/
theorem World.exists_small (w : World Nd C X) (L₀ : ℕ) : ∃ u, w.Small L₀ 1 u := by
  have key {n u : ℕ} (h : n ≤ u) : n < 2 ^ u := h.trans_lt Nat.lt_two_pow_self
  refine ⟨Fintype.card C.Area + Fintype.card C.Cell + Fintype.card C.Region + Fintype.card C.Chunk +
    Fintype.card C.Part + Fintype.card C.Plain + Nat.card Nd + 3249 * (w.p.R + 1) + 2 * planeBound w.p L₀ w.L.nI,
    ⟨(key ?_).le, key ?_, (key ?_).le, (key ?_).le, (key ?_).le, (key ?_).le⟩, (key ?_).le, (key ?_).le,
    (key ?_).le⟩ <;> omega

namespace World.Small

variable [Finite Nd] {L₀ k u a b : ℕ} (h : w.Small L₀ k u)
include h

section Constants

omit [Fintype X] [DecidableEq X] [Finite Nd]

theorem slots_le : 3249 ≤ 2 ^ u := le_trans (by omega) h.consts

theorem passes_le : w.p.R + 2 ≤ 2 ^ u := le_trans (by omega) h.consts

theorem two_le : 2 ≤ 2 ^ u := le_trans (by decide) h.slots_le

/-- A type with no more elements than there are frame pairs has exponent 1. -/
theorem const {α : Type} [Fintype α] (hα : Fintype.card α ≤ 3249 := by decide) : CardLe (2 ^ u) α 1 :=
  .of_le h.two_le (Nat.card_eq_fintype_card.trans_le (hα.trans h.slots_le))

theorem bool : CardLe (2 ^ u) Bool 1 := .bool h.two_le

theorem frames : CardLe (2 ^ u) Frame 1 := h.const (card_frame.trans_le (by decide))

/-- The number of frame pairs. -/
theorem slots : CardLe (2 ^ u) Slot 1 := h.const card_slot.le

theorem helpers : CardLe (2 ^ u) Helper 1 := h.const (by simp)

/-- The number of tracks. -/
theorem tracks : CardLe (2 ^ u) (Fam w.p.R) 1 :=
  .of_le h.two_le (Nat.card_eq_fintype_card.trans_le ((card_fam_le _).trans (le_trans (by omega) h.consts)))

theorem chunks : CardLe (2 ^ u) C.Chunk 1 := .of_le h.two_le (Nat.card_eq_fintype_card.trans_le h.codes.chunk)

/-- The number of noise factors. -/
theorem lanes : CardLe (2 ^ u) ({π : Plane w.p // π.Valid L₀ w.L.nI} × Bool) 1 := by
  refine .of_le h.two_le (le_trans ?_ h.planes)
  rw [Nat.card_prod, mul_comm]
  exact Nat.mul_le_mul (by simp) (card_planes_le ..)

/-- The number of noise products. -/
theorem noiseProducts : CardLe (2 ^ u) {π : Plane w.p // π.Valid L₀ w.L.nI} 1 :=
  h.lanes.of_injective (Prod.mk_left_injective false)

end Constants

section Terms

omit [Fintype X] [DecidableEq X]

theorem allNodes : CardLe (2 ^ u) Nd 1 := .of_le h.two_le h.nodes

/-- Lemma 24.56: the number of literals. -/
theorem card_lit_lt : Fintype.card (Lit Nd C) + 1 ≤ (2 ^ u) ^ (k + 4) := by
  have := Fintype.ofFinite Nd
  rw [← pow_mul, mul_comm]
  exact Keys.card_lit_lt h.codes (Nat.card_eq_fintype_card.ge.trans h.nodes) le_rfl
    ((Nat.pow_le_pow_iff_right one_lt_two).1 (le_trans (by decide) h.slots_le))

theorem lits : CardLe (2 ^ u) (Lit Nd C) (k + 4) :=
  ⟨h.two_le, inferInstance, Nat.card_eq_fintype_card.trans_le (Nat.le_of_succ_le h.card_lit_lt)⟩

/-- The number of sets of at most `m` literals. -/
theorem litSets (m : ℕ) : CardLe (2 ^ u) {t : Finset (Lit Nd C) // #t ≤ m} ((k + 4) * m) := by
  have s := (AtMost.univ (α := Lit Nd C) Nat.card_eq_fintype_card.le).subsets m
  exact AtMost.cardLe (s := {t | #t ≤ m}) (s.mono (fun _ ht => ⟨Set.subset_univ _, ht⟩)
    (pow_mul (2 ^ u) _ m ▸ Nat.pow_le_pow_left h.card_lit_lt m)) h.two_le

/-- The number of sets of at most `m` nodes. -/
theorem nodeSets (m : ℕ) : CardLe (2 ^ u) {K : Finset Nd // #K ≤ m} (2 * m) :=
  ((h.allNodes.subtype fun _ => True).subsets m).of_imp fun _ hK => ⟨fun _ _ => trivial, hK⟩

/-- The number of short terms. -/
theorem short : CardLe (2 ^ u) {t : Finset (Lit Nd C) // #t ≤ w.p.nS} (w.Q k) :=
  (h.litSets _).mono (mul_le_expQ _ _ _ le_rfl)

/-- The number of cores of all noise factors. -/
theorem cores (c : Bool) : CardLe (2 ^ u) {K // ∃ π a, w.IsCore c π a K} (w.Q k) :=
  h.short.of_imp fun _ ⟨_, _, hK⟩ => (Fresh.card_le hK).trans (by have := w.p.le_nS; omega)

/-- The number of grids of term width `wt` on a sheet. -/
private theorem grids_sharp (c : Bool) : CardLe (2 ^ u) {x : w.Gr // w.L.Valid c w.p.wt x} (w.p.Q₀ (k + 4)) :=
  (w.L.cardLe_valid c h.passes_le h.card_lit_lt).mono (by unfold Consts.Q₀; omega)

/-- The same with the exponent Q, which will do for the tags and contents as well. -/
theorem grids (c : Bool) : CardLe (2 ^ u) {x : w.Gr // w.L.Valid c w.p.wt x} (w.Q k) :=
  (h.grids_sharp c).mono (Q₀_le_expQ ..)

theorem tags (c : Bool) : CardLe (2 ^ u) {x : w.Gr // ∃ f, w.L.TagOf c f x} (w.Q k) :=
  (h.grids c).of_imp fun _ ⟨_, hx⟩ => hx.valid

theorem contents (c : Bool) : CardLe (2 ^ u) {x : w.Gr // ∃ f i, w.L.Content c f i x} (w.Q k) :=
  (h.grids c).of_imp fun _ ⟨_, _, hx⟩ => hx.valid_wt

/-- The number of literals and grids of either sheet. -/
private theorem atoms :
    CardLe (2 ^ u) {a : w.At // (∃ l, a = .lit l) ∨ ∃ c, w.L.IsAtom c a} (w.p.Q₀ (k + 4) + 2) := by
  refine (((h.lits.mono (b := w.p.Q₀ (k + 4)) (by unfold Consts.Q₀; omega)).sum
    (h.bool.sigma fun c => h.grids_sharp c)).of_range (Sum.elim .lit fun x => .grid x.2) ?_).mono
  rintro (l | x) ha
  · exact ⟨.inl l, rfl⟩
  · obtain ⟨_, e⟩ | ⟨c, hx⟩ := ha
    · cases e
    · exact ⟨.inr ⟨c, x, hx⟩, rfl⟩

end Terms

/-- Lemma 24.57(b): a feasible set consists of a bounded number of atoms, so these sets have exponent Q. -/
theorem feasible : CardLe (2 ^ u) {θ // w.ground.Feasible θ} (w.Q k) := by
  refine (h.atoms.subsets _).of_imp ?_
  rintro θ ⟨T, ρ, sub, hT, hρ⟩
  refine ⟨fun a ha => ?_, (card_le_card sub).trans ?_⟩
  · rcases mem_union.1 (sub ha) with ha | ha
    · exact (mem_union.1 ha).imp (fun ha => (hT.of a ha).imp fun _ e => e.1) fun ha => ⟨_, (hρ _).mem a ha⟩
    · exact .inr ⟨_, (hρ _).mem a ha⟩
  · have := card_union_le (T ∪ ρ false) (ρ true)
    have := card_union_le T (ρ false)
    have : #T ≤ w.nP + 2 * w.p.nB + 24 := hT.card_le
    have := (hρ false).card
    have := (hρ true).card
    omega

/-- So the counts of `CountingStatesAndOptions` apply. -/
theorem counted : w.ground.Counted (2 ^ u) (w.Q k) 1 := ⟨h.feasible, h.helpers, h.chunks⟩

/-- The number of feasible zone terms. -/
theorem terms : CardLe (2 ^ u) {t : ZTerm w.At // w.ground.Feasible t.2} (w.Q k + 1) := h.counted.terms

/-- The number of output grids of both sheets. -/
theorem outputGrids : CardLe (2 ^ u) {φ // ∃ c, w.ground.Terminal c φ} (w.Q k + 1) := h.counted.cardLe_terminal.mono

/-- The number of factor cores. -/
theorem factorCores (c : Bool) : CardLe (2 ^ u) {lam // ∃ k, w.ground.IsLaneCore c k lam} (w.Q k) :=
  h.counted.cardLe_isLaneCore c

/-- The number of helper tags. -/
theorem helperTags (c : Bool) : CardLe (2 ^ u) {t // ∃ k g, w.ground.IsHTag c k g t} (2 * w.Q k) :=
  (h.counted.cardLe_isHTag c).mono (by have : 60 ≤ w.Q k := le_expQ ..; omega)

/-- The number of options, for all frames. -/
theorem frameOptions (p : Base w.ground) : CardLe (2 ^ u) {ς // ∃ g, p.IsOpt g ς} (3 * w.Q k) :=
  (h.counted.cardLe_isOpt p).mono (by have : 60 ≤ w.Q k := le_expQ ..; omega)

/-- The number of states, of all frame pairs. -/
theorem allStates (p : Datum w.ground) : CardLe (2 ^ u) {Y // ∃ g, p.IsState g Y} (5 * w.Q k + 10) :=
  (h.counted.cardLe_isState p).mono

/-- The number of pairs of a frame pair and one of its states. -/
theorem states (p : Datum w.ground) :
    CardLe (2 ^ u) {q : Slot × Triple w.At // p.IsState q.1 q.2} (5 * w.Q k + 10) :=
  ((h.slots.prod (h.counted.cardLe_isState p)).of_range (fun x => (x.1, x.2.1))
    fun q hq => ⟨(q.1, ⟨q.2, _, hq⟩), rfl⟩).mono

/-- The number of carriers of all noise products. They are states or contents. -/
theorem carriers (p : Datum w.ground) : CardLe (2 ^ u) {x // ∃ π, p.IsCarrier π x} (6 * w.Q k) := by
  refine (((h.allStates p).sum (h.contents p.me)).of_range (Sum.elim (fun Y => Cont.state Y) fun x => .win x) ?_).mono
    (by have : 60 ≤ w.Q k := le_expQ ..; omega)
  rintro (Y | x) ⟨π, hx⟩
  exacts [⟨.inl ⟨Y, _, hx.2⟩, rfl⟩, ⟨.inr ⟨x, _, _, hx.1⟩, rfl⟩]

end World.Small

namespace World.Small

variable [Finite Nd] {k u a b : ℕ} {G : Sized w} (h : w.Small G.L₀ k u) (ha : G.nLeg ≤ (2 ^ u) ^ a)
include h ha

/-- A name is a noise product, a carrier and a number. -/
private theorem names_sharp : CardLe (2 ^ u) {y // G.IsName y} (6 * w.Q k + 1 + a) :=
  ((h.noiseProducts.prod ((h.carriers G.toDatum).prod (.fin h.two_le ha))).of_range (fun x => Name.mk x.1 x.2.1 x.2.2)
    fun _ hy => ⟨(⟨_, hy.plane⟩, ⟨_, _, hy.cont⟩, ⟨_, hy.lt⟩), rfl⟩).mono

/-- The number of names, as in Lemma 24.57(c). -/
theorem names : CardLe (2 ^ u) {y // G.IsName y} (9 * w.Q k + a) :=
  (h.names_sharp ha).mono (by have : 60 ≤ w.Q k := le_expQ ..; omega)

/-- The number of cofactor indices. -/
theorem legs : CardLe (2 ^ u) {d // G.IsLeg d} (10 * w.Q k + a) :=
  (((h.names_sharp ha).prod (h.bool.prod ((h.cores G.me).prod (h.tags G.me)))).of_range
    (fun x => Leg.mk x.1 x.2.1 x.2.2.1 x.2.2.2) fun d hd =>
      ⟨(⟨_, hd.name⟩, d.a, ⟨_, _, _, hd.core⟩, ⟨_, _, hd.tag⟩), rfl⟩).mono
    (by have : 60 ≤ w.Q k := le_expQ ..; omega)

/-- The number of factor contents. -/
theorem factorContents : CardLe (2 ^ u) {c // G.IsFactorContent c} (13 * w.Q k + a) :=
  (((h.legs ha).prod (h.frameOptions G.toBase)).of_range (fun x => LCont.mk x.1 x.2)
    fun _ hc => ⟨(⟨_, hc.leg⟩, ⟨_, _, hc.opt⟩), rfl⟩).mono

/-- A helper name is a factor content, a helper tag, a mode and a number. -/
private theorem helperNames_sharp (hb : ∀ e, G.nH e ≤ (2 ^ u) ^ b) :
    CardLe (2 ^ u) {v // G.IsHName v} (14 * w.Q k + 7 + a + b) :=
  (((h.factorContents ha).prod
      ((h.counted.cardLe_isHTag G.me).prod (h.bool.sigma fun e => .fin h.two_le (hb e)))).of_range
    (fun x => HName.mk x.1 x.2.1 x.2.2.1 x.2.2.2) fun v hv =>
      ⟨(⟨_, hv.cont⟩, ⟨_, _, _, hv.tag⟩, ⟨v.e, _, hv.lt⟩), rfl⟩).mono

/-- The number of helper names. -/
theorem helperNames (hb : ∀ e, G.nH e ≤ (2 ^ u) ^ b) : CardLe (2 ^ u) {v // G.IsHName v} (15 * w.Q k + a + b) :=
  (h.helperNames_sharp ha hb).mono (by have : 60 ≤ w.Q k := le_expQ ..; omega)

/-- The number of helper indices. -/
theorem helperIndices (hb : ∀ e, G.nH e ≤ (2 ^ u) ^ b) : CardLe (2 ^ u) {v // G.IsHelperIndex v} (16 * w.Q k + a + b) :=
  (((h.helperNames ha hb).prod (h.factorCores G.me)).of_range (fun x => HelperIndex.mk x.1 x.2)
    fun _ hv => ⟨(⟨_, hv.toIsHName⟩, ⟨_, _, hv.core⟩), rfl⟩).mono

/-- **Lemma 24.57(d).** The number of window indices, of all spaces together. -/
theorem indices (hb : ∀ e, G.nH e ≤ (2 ^ u) ^ b) :
    CardLe (2 ^ u) {o // ∃ s, G.IsIdx s o} (17 * w.Q k + a + b) := by
  -- A window index is an output grid, a window of P, a base term, a cofactor index, a factor content, or a helper index
  -- with a side. The second and third are feasible sets.
  refine ((h.outputGrids.sum (h.feasible.sum (h.feasible.sum ((h.legs ha).sum ((h.factorContents ha).sum
    (h.bool.prod (h.helperIndices ha hb))))))).of_range (Sum.elim (fun φ => WIdx.atom φ)
      (Sum.elim (fun θ => .set θ) (Sum.elim (fun θ => .base θ) (Sum.elim (fun d => .leg d)
        (Sum.elim (fun c => .cont c) fun x => .helper x.1 x.2))))) ?_).mono (by have : 60 ≤ w.Q k := le_expQ ..; omega)
  rintro (φ | θ | β | d | c | ⟨z, v⟩) ⟨s, hs⟩ <;> cases s <;> try exact hs.elim
  exacts [⟨.inl ⟨φ, _, hs⟩, rfl⟩, ⟨.inl ⟨φ, _, hs⟩, rfl⟩, ⟨.inr (.inl ⟨θ, G.feasible_of_mem_PP hs⟩), rfl⟩,
    ⟨.inr (.inr (.inl ⟨β, Ground.IsBase.feasible hs⟩)), rfl⟩, ⟨.inr (.inr (.inr (.inl ⟨d, hs.1⟩))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inl ⟨c, hs.1⟩)))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inr (z, ⟨v, hs.2.1⟩))))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inr (z, ⟨v, hs.2.1⟩))))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inr (z, ⟨v, hs.2.1⟩))))), rfl⟩]

end World.Small

end IndependentFactors.Noise

end Pke
