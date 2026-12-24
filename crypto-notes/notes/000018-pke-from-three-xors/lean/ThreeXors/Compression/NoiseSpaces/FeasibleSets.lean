import ThreeXors.Compression.NoiseSpaces.FramesAndSlots
import ThreeXors.Compression.NoiseSpaces.TracksColorsAndGrids
import ThreeXors.ThinTables.Windows.NamedDisjointSets

/-! # Helper codes and feasible sets

Section 24.5. A window of the noise is described by several groups of atoms, which have different sources and so cannot
conflict. A set of atoms is feasible if each group is under control, and then it describes a large window
(`Feasible.thick`).

The arguments on states and moves need only a few facts about grids. `Ground` collects them, for an abstract type of
atoms. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys

/-- Helper codes (Definition 24.20), for a palette in which `Chain c` holds of the sources with a color of the sheet
`c`. The sources of the helpers have no color. They have a flag, which consists of a sheet and possibly a sort. -/
structure HelperCodes (C : Codes) (Chain : Bool → Src C → Prop) : Type where
  /-- The flag of a source, if it has one. -/
  own : Src C → Option (Bool × Option Srt)
  not_chain : ∀ c v, Chain c v → own v = none
  /-- The region code c⁰ of each sheet and helper, for the lower zone. -/
  low : Bool → Helper → C.Region
  low_inj : ∀ c, (low c).Injective
  own_low : ∀ c h, own (.inl (low c h)) = some (c, none)
  /-- The upper code of each sheet and helper. Its primary part and its region code c¹ have the index `none`. -/
  high : Bool → Helper → Code C
  high_inj : ∀ c, Function.Injective fun h => (high c h).region none
  high_part_inj : ∀ c, Function.Injective fun h => (high c h).part
  own_high : ∀ c h o, own (.inl ((high c h).region o)) = some (c, some h.1)
  own_high_part : ∀ c h, own (.inr (.inr (high c h).part)) = some (c, some h.1)
  /-- A partition for each sheet, which gives each sort its own part of the lower zone. -/
  part : Bool → C.Part
  own_part : ∀ c, own (.inr (.inr (part c))) = some (c, none)
  /-- The part of each sort. -/
  cell : Srt → C.Cell
  cell_inj : cell.Injective

/-- A configuration (Definition 24.21) with an abstract type `A` of atoms. Of sheet-feasible sets and output grids it
remembers only Definition 24.18 and Corollary 24.19(a),(b). -/
structure Ground (Nd : Type) (C : Codes) (X A : Type) [Fintype X] [DecidableEq X] : Type where
  /-- The set system. -/
  sys : System Nd C X
  /-- A literal as an atom. -/
  lit : Lit Nd C → A
  lit_inj : lit.Injective
  /-- The set of an atom. -/
  set : A → Finset X
  set_lit : ∀ l, set (lit l) = sys.real l
  /-- The sources with a color of each sheet. -/
  Chain : Bool → Src C → Prop
  chain_disjoint : ∀ r, Chain false r → ¬Chain true r
  /-- The helper codes. -/
  codes : HelperCodes C Chain
  /-- The sheet-feasible sets of each sheet. -/
  Real : Bool → Finset A → Prop
  /-- The output grids of each sheet. -/
  Terminal : Bool → A → Prop
  /-- The width of the term inside a sheet-feasible set. -/
  n₀ : ℕ
  /-- The number of neutral literals allowed in a base datum. -/
  nP : ℕ
  /-- The number of literals in a base term. -/
  nB : ℕ
  le_nB : 18 ≤ nB
  real_mono : ∀ c θ θ', θ ⊆ θ' → Real c θ' → Real c θ
  /-- A sheet-feasible set contains a short term in the colors of its sheet. -/
  real_term : ∀ c θ, Real c θ → ∃ t : Finset (Lit Nd C),
    Fresh (fun l => ∃ v, source l = some v ∧ Chain c v) n₀ t ∧ sys.meet t ⊆ θ.inf set
  /-- Any sixteen output grids are sheet-feasible. -/
  real_terminal : ∀ c F, #F ≤ 16 → (∀ φ ∈ F, Terminal c φ) → Real c F
  exists_terminal : ∀ c, ∃ φ, Terminal c φ

/-- A zone term (Definition 24.22): a zone, `false` for the lower one, and a set of atoms. -/
abbrev ZTerm (A : Type) : Type := Bool × Finset A

/-- A window pair (Definition 24.22): a set of atoms for each zone, its lower and upper component. -/
abbrev WindowPair (A : Type) : Type := Bool → Finset A

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A]

/-- The zone term cut by a window pair, the paper's O ∧ W: it gains the component of `W` for its zone. -/
def ZTerm.cut (t : ZTerm A) (W : WindowPair A) : ZTerm A := (t.1, t.2 ∪ W t.1)

namespace Ground

variable (w : Ground Nd C X A)

/-- The intersection of the sets of the given atoms. -/
def meet (θ : Finset A) : Finset X := θ.inf w.set

/-- The lower zone for `false`, and the upper zone for `true`. -/
def zone (z : Bool) : Finset X := w.sys.zone (bif z then .high else .low)

/-- The set of a zone term: its zone intersected with the sets of its atoms. -/
def ztermSet (t : ZTerm A) : Finset X := w.zone t.1 ∩ w.meet t.2

/-- The set of a window pair, which in each zone is the set of the component for that zone. -/
def winPairSet (W : WindowPair A) : Finset X := w.ztermSet (false, W false) ∪ w.ztermSet (true, W true)

/-- A node of the tree, as an atom. -/
def node (ν : Nd) : A := w.lit (.node ν)

/-- The atoms in `T` form a consistent term of at most `n` literals, all of which satisfy `P`. -/
structure Term (P : Lit Nd C → Prop) (n : ℕ) (T : Finset A) : Prop where
  of : ∀ a ∈ T, ∃ l, a = w.lit l ∧ P l
  noClash : ∀ l l', w.lit l ∈ T → w.lit l' ∈ T → ¬l.Clash l'
  card_le : #T ≤ n

/-- The literal has a color of the sheet `c`. -/
def HasColor (c : Bool) (l : Lit Nd C) : Prop := ∃ v, source l = some v ∧ w.Chain c v

/-- The flag of a literal, which is that of its source: a sheet and possibly a sort. -/
def flagOf (l : Lit Nd C) : Option (Bool × Option Srt) := (source l).bind w.codes.own

/-- The literal has a flag of the sheet `c`. -/
def HasFlag (c : Bool) (l : Lit Nd C) : Prop := ∃ o, w.flagOf l = some (c, o)

/-- The flagged literals of the sheet `c`, which as in the paper include the nodes. -/
def Local (c : Bool) (l : Lit Nd C) : Prop := (∃ ν, l = .node ν) ∨ w.HasFlag c l

/-- The literal has neither a color nor a flag. -/
def Neutral (l : Lit Nd C) : Prop := ∀ c, ¬w.HasColor c l ∧ ¬w.HasFlag c l

/-- `F` is a set of at most `n` output grids of the sheet `c`. -/
structure Terminals (c : Bool) (n : ℕ) (F : Finset A) : Prop where
  of : ∀ φ ∈ F, w.Terminal c φ
  card_le : #F ≤ n

/-- `K` is a set of at most `n` nodes above the middle depth of the tree. The sets of such nodes contain the lower
zone. -/
structure UpperNodes (n : ℕ) (K : Finset A) : Prop where
  of : ∀ a ∈ K, ∃ ν, a = w.node ν ∧ w.sys.depth ν < w.sys.mid
  card_le : #K ≤ n

/-- The bound on the literals without color in a feasible set. -/
def κ₀ : ℕ := w.nP + 2 * w.nB + 24

/-- The number of sets that must overlap in the set system: `κ₀` literals without color, and a term for each sheet. -/
def κ : ℕ := w.κ₀ + 2 * w.n₀

/-- A feasible set (Definition 24.22) is covered by a short consistent term without colors and a sheet-feasible set for
each sheet. -/
def Feasible (θ : Finset A) : Prop :=
  ∃ (T : Finset A) (ρ : Bool → Finset A), θ ⊆ T ∪ ρ false ∪ ρ true ∧ w.Term (fun l => ∀ c, ¬w.HasColor c l) w.κ₀ T ∧
    ∀ c, w.Real c (ρ c)

/-- A thick set contains a κ-basic set, so the tables that are blind to it are thin. -/
def Thick (T : Finset X) : Prop := ∃ z L, #L ≤ w.κ ∧ NoClash L ∧ w.sys.basicSet z L ⊆ T

/-- The thin space U_κ, spanned by the tables that are blind to a κ-basic set. -/
noncomputable def U : Submodule F2 (Table X) := w.sys.space w.κ

variable {w} {θ θ' T T' : Finset A} {x : X} {a : A} {t : ZTerm A} {W : WindowPair A} {P P' : Lit Nd C → Prop} {n n' : ℕ}
  {c : Bool}

omit [DecidableEq A] in
theorem mem_meet : x ∈ w.meet θ ↔ ∀ a ∈ θ, x ∈ w.set a := by
  rw [← singleton_subset_iff, meet, Finset.le_inf_iff]
  simp
omit [DecidableEq A] in
@[simp] theorem meet_empty : w.meet ∅ = univ := inf_empty
omit [DecidableEq A] in
@[simp] theorem meet_singleton : w.meet {a} = w.set a := inf_singleton
@[simp] theorem meet_insert : w.meet (insert a θ) = w.set a ∩ w.meet θ := inf_insert
@[simp] theorem meet_union : w.meet (θ ∪ θ') = w.meet θ ∩ w.meet θ' := inf_union
omit [DecidableEq A] in
theorem meet_antitone (h : θ ⊆ θ') : w.meet θ' ⊆ w.meet θ := inf_mono h
omit [DecidableEq A] in
@[simp] theorem set_node (ν : Nd) : w.set (w.node ν) = w.sys.la ν := w.set_lit _
omit [DecidableEq A] in
@[simp] theorem mem_zone_false : x ∈ w.zone false ↔ x ∈ w.sys.low := .rfl
omit [DecidableEq A] in
@[simp] theorem mem_zone_true : x ∈ w.zone true ↔ x ∉ w.sys.low := mem_compl
omit [DecidableEq A] in
theorem mem_ztermSet : x ∈ w.ztermSet t ↔ x ∈ w.zone t.1 ∧ x ∈ w.meet t.2 := mem_inter
omit [DecidableEq A] in
theorem ztermSet_subset_meet : w.ztermSet t ⊆ w.meet t.2 := inter_subset_right
omit [DecidableEq A] in
theorem ztermSet_antitone {z : Bool} (h : θ ⊆ θ') : w.ztermSet (z, θ') ⊆ w.ztermSet (z, θ) :=
  inter_subset_inter_left (meet_antitone h)

omit [DecidableEq A] in
theorem mem_winPairSet {z : Bool} (hz : x ∈ w.zone z) : x ∈ w.winPairSet W ↔ x ∈ w.meet (W z) := by
  cases z <;> simp_all [winPairSet, mem_ztermSet]

omit [DecidableEq A] in
theorem ztermSet_subset_winPairSet (W : WindowPair A) (z : Bool) : w.ztermSet (z, W z) ⊆ w.winPairSet W := by
  cases z
  exacts [subset_union_left, subset_union_right]

omit [DecidableEq A] in
@[simp] theorem winPairSet_const (θ : Finset A) : w.winPairSet (fun _ => θ) = w.meet θ := by
  ext x
  by_cases h : x ∈ w.sys.low <;> simp [winPairSet, mem_ztermSet, h]

/-- Cutting a zone term by a window pair intersects their sets. -/
theorem ztermSet_cut (t : ZTerm A) (W : WindowPair A) : w.ztermSet (t.cut W) = w.ztermSet t ∩ w.winPairSet W := by
  ext x
  have := @mem_winPairSet _ _ _ _ _ _ w x W t.1
  simp only [ZTerm.cut, mem_ztermSet, meet_union, mem_inter]
  tauto

omit [DecidableEq A] in
theorem Term.mono (h : w.Term P n T) (hT : T' ⊆ T) (hP : ∀ l, P l → P' l) (hn : n ≤ n') : w.Term P' n' T' :=
  ⟨fun a ha => (h.of a (hT ha)).imp fun l e => ⟨e.1, hP l e.2⟩, fun l l' e e' => h.noClash l l' (hT e) (hT e'),
    (card_le_card hT).trans (h.card_le.trans hn)⟩

omit [DecidableEq A] in
theorem Term.empty : w.Term P n ∅ := ⟨by simp, by simp, by simp⟩

omit [DecidableEq A] in
theorem Term.prop (h : w.Term P n T) {l} (hl : w.lit l ∈ T) : P l :=
  let ⟨_, e, h⟩ := h.of _ hl
  w.lit_inj e ▸ h

/-- Terms from two pools that do not conflict have a consistent union. -/
theorem Term.union (h : w.Term P n T) (h' : w.Term P' n' T') (e : ∀ l l', P l → P' l' → ¬l.Clash l') :
    w.Term (fun l => P l ∨ P' l) (n + n') (T ∪ T') := by
  refine ⟨fun a ha => ?_, fun l l' hl hl' => ?_, (card_union_le _ _).trans (add_le_add h.card_le h'.card_le)⟩
  · rcases mem_union.1 ha with ha | ha
    exacts [(h.of a ha).imp fun l e => ⟨e.1, .inl e.2⟩, (h'.of a ha).imp fun l e => ⟨e.1, .inr e.2⟩]
  · rcases mem_union.1 hl with hl | hl <;> rcases mem_union.1 hl' with hl' | hl'
    exacts [h.noClash _ _ hl hl', e _ _ (h.prop hl) (h'.prop hl'), fun c => e _ _ (h.prop hl') (h'.prop hl) c.symm,
      h'.noClash _ _ hl hl']

section Flags

omit [DecidableEq A]

variable {l l' : Lit Nd C} {c' : Bool}

/-- Literals that conflict have the same source, and so the same flag. -/
theorem flagOf_eq_of_clash (e : l.Clash l') : w.flagOf l = w.flagOf l' := by
  rw [flagOf, source_eq_of_clash e, flagOf]

theorem HasColor.of_clash (h : w.HasColor c l) (e : l.Clash l') : w.HasColor c l' := by
  rwa [HasColor, ← source_eq_of_clash e]

theorem HasFlag.of_clash (h : w.HasFlag c l) (e : l.Clash l') : w.HasFlag c l' := by
  rwa [HasFlag, ← flagOf_eq_of_clash e]

theorem HasColor.unique (h : w.HasColor c l) (h' : w.HasColor c' l) : c = c' := by
  obtain ⟨v, e, h⟩ := h
  obtain ⟨v', e', h'⟩ := h'
  obtain rfl := Option.some.inj (e.symm.trans e')
  have := w.chain_disjoint v
  cases c <;> cases c' <;> simp_all

theorem HasFlag.unique (h : w.HasFlag c l) (h' : w.HasFlag c' l) : c = c' :=
  (Prod.mk.inj (Option.some.inj (h.choose_spec.symm.trans h'.choose_spec))).1

theorem HasFlag.not_hasColor (h : w.HasFlag c l) : ¬w.HasColor c' l := by
  rintro ⟨v, e, h'⟩
  simp [HasFlag, flagOf, e, w.codes.not_chain c' v h'] at h

theorem not_hasColor_node (ν : Nd) : ¬w.HasColor c (.node ν) := by simp [HasColor, source]

theorem not_hasFlag_node (ν : Nd) : ¬w.HasFlag c (.node ν) := by simp [HasFlag, flagOf, source]

theorem neutral_node (ν : Nd) : w.Neutral (.node ν) := fun _ => ⟨not_hasColor_node ν, not_hasFlag_node ν⟩

theorem Local.uncolored (h : w.Local c l) : ¬w.HasColor c' l := by
  rcases h with ⟨ν, rfl⟩ | h
  exacts [not_hasColor_node ν, h.not_hasColor]

/-- Flagged literals of different sheets do not conflict. -/
theorem Local.not_clash (h : w.Local c l) (h' : w.Local c' l') (hc : c ≠ c') : ¬l.Clash l' := fun e => by
  rcases h with ⟨ν, rfl⟩ | h
  · exact not_node_clash ν _ e
  rcases h' with ⟨ν, rfl⟩ | h'
  exacts [not_clash_node ν _ e, hc ((h.of_clash e).unique h')]

/-- A flagged literal does not conflict with a neutral one. -/
theorem Local.not_clash_neutral (h : w.Local c l) (h' : w.Neutral l') : ¬l.Clash l' := fun e => by
  rcases h with ⟨ν, rfl⟩ | h
  exacts [not_node_clash ν _ e, (h' c).2 (h.of_clash e)]

end Flags

omit [DecidableEq A] in
/-- A term of atoms comes from a term of literals in the set system. -/
theorem Term.exists_lits (h : w.Term P n T) :
    ∃ L : Finset (Lit Nd C), NoClash L ∧ #L ≤ n ∧ (∀ l ∈ L, P l) ∧ w.sys.meet L ⊆ w.meet T := by
  refine ⟨T.preimage w.lit w.lit_inj.injOn, fun l hl l' hl' => h.noClash l l' (mem_preimage.1 hl) (mem_preimage.1 hl'),
    (card_le_card_of_injOn w.lit (fun l hl => mem_preimage.1 hl) w.lit_inj.injOn).trans h.card_le,
    fun l hl => h.prop (mem_preimage.1 hl), fun x hx => mem_meet.2 fun a ha => ?_⟩
  obtain ⟨l, rfl, -⟩ := h.of a ha
  exact w.set_lit l ▸ System.mem_meet.1 hx l (mem_preimage.2 ha)

omit [DecidableEq A] in
theorem Terminals.empty : w.Terminals c n ∅ := ⟨by simp, by simp⟩

theorem Terminals.union {F F' : Finset A} (h : w.Terminals c n F) (h' : w.Terminals c n' F') :
    w.Terminals c (n + n') (F ∪ F') :=
  ⟨fun φ hφ => (mem_union.1 hφ).elim (h.of φ) (h'.of φ), (card_union_le _ _).trans (add_le_add h.card_le h'.card_le)⟩

omit [DecidableEq A] in
/-- The empty set is sheet-feasible. -/
theorem real_empty : w.Real c ∅ := w.real_terminal c ∅ (by simp) (by simp)

theorem Feasible.mono (h : w.Feasible θ') (hθ : θ ⊆ θ') : w.Feasible θ :=
  let ⟨T, ρ, sub, h⟩ := h
  ⟨T, ρ, hθ.trans sub, h⟩

omit [DecidableEq A] in
theorem Thick.mono {S S' : Finset X} (h : w.Thick S) (hS : S ⊆ S') : w.Thick S' :=
  let ⟨z, L, card, hL, sub⟩ := h
  ⟨z, L, card, hL, sub.trans hS⟩

omit [DecidableEq A] in
/-- A table that is blind to a thick set is thin. -/
theorem Thick.Bl_le {S : Finset X} (h : w.Thick S) : Bl S ≤ w.U :=
  let ⟨z, _, card, hL, sub⟩ := h
  (Bl_antitone sub).trans (System.Bl_basicSet_le_space z card hL)

omit [DecidableEq A] in
/-- If the set system is κ-wise `d`-intersecting, then a thick set has at least `d` coordinates. -/
theorem Thick.le_card {S : Finset X} (h : w.Thick S) {d : ℕ} (hσ : w.sys.Meets w.κ d) : d ≤ #S :=
  let ⟨z, L, card, hL, sub⟩ := h
  (hσ z L card hL).trans (card_le_card sub)

/-- **Lemma 24.23.** The set of a feasible zone term is thick. The literals without color and the terms of the two
sheets have different sources, so their union is consistent. -/
theorem Feasible.thick (h : w.Feasible t.2) : w.Thick (w.ztermSet t) := by
  -- Take the term L of the literals without color, and a term M c inside the sheet-feasible set of each sheet.
  obtain ⟨T, ρ, sub, hT, hρ⟩ := h
  obtain ⟨L, nL, cL, oL, sL⟩ := hT.exists_lits
  choose M hM sM using fun c => w.real_term c _ (hρ c)
  have nM c := (hM c).noClash
  have cM c := (hM c).card_le
  have oM c := (hM c).mem
  -- Whatever conflicts with a literal of M c has a color of the sheet c.
  have own : ∀ c, ∀ l ∈ M c, ∀ l', l.Clash l' → w.HasColor c l' := fun c l hl l' e =>
    (oM c l hl).elim (fun ⟨ν, h⟩ => absurd (h ▸ e) (not_node_clash ν l')) fun h => HasColor.of_clash h e
  -- So the union of the three terms is short and consistent, and it lies inside the zone term.
  refine ⟨bif t.1 then .high else .low, L ∪ (M false ∪ M true), ?_, noClash_union.2 ⟨nL, noClash_union.2 ⟨nM _, nM _,
    fun l hl l' hl' e => ?_⟩, fun l hl l' hl' e => ?_⟩, inter_subset_inter_left ?_⟩
  · have := card_union_le L (M false ∪ M true)
    have := card_union_le (M false) (M true)
    have := cM false
    have := cM true
    unfold κ
    omega
  · exact Bool.false_ne_true ((own _ l hl l' e).unique ((own _ l' hl' l e.symm).of_clash e))
  · rcases mem_union.1 hl' with h | h <;> exact oL l hl _ (own _ l' h l e.symm)
  · refine .trans ?_ (meet_antitone sub)
    rw [System.meet_union, System.meet_union, meet_union, meet_union, inter_assoc]
    exact inter_subset_inter sL (inter_subset_inter (sM _) (sM _))

end Ground

/-- A base datum (Definition 24.24): a sheet, and the windows that enter the noise from the scheme. These are described
by neutral literals and output grids of the other sheet. -/
structure Base (w : Ground Nd C X A) : Type where
  /-- The sheet of the design. The other sheet is `!me`. -/
  me : Bool
  /-- The paper's 𝔎: the windows of the further summands that may be added to the frame g_*. -/
  KK : Set (Finset A)
  /-- The paper's 𝔓: the windows of the space P. -/
  PP : Set (Finset A)
  /-- One member of 𝔓 and three of 𝔎 need only eight output grids and a short neutral term between them. -/
  cover : ∀ P ∈ insert ∅ PP, ∀ K₁ ∈ insert ∅ KK, ∀ K₂ ∈ insert ∅ KK, ∀ K₃ ∈ insert ∅ KK,
    ∃ F T, P ∪ K₁ ∪ K₂ ∪ K₃ ⊆ F ∪ T ∧ w.Terminals (!me) 8 F ∧ w.Term w.Neutral w.nP T

/-- **Lemma 24.25.** The union of these groups is feasible: a sheet-feasible set `ρ`, a term `H` of flagged literals,
output grids `F` of the other sheet, up to four members of the base datum, and a term `Q` of flagged literals of the
other sheet. -/
theorem Base.feasible_split {w : Ground Nd C X A} (b : Base w) {ρ H F P K₁ K₂ K₃ Q : Finset A} (hρ : w.Real b.me ρ)
    (hH : w.Term (w.Local b.me) (2 * w.nB + 18) H) (hF : w.Terminals (!b.me) 8 F) (hP : P ∈ insert ∅ b.PP)
    (h₁ : K₁ ∈ insert ∅ b.KK) (h₂ : K₂ ∈ insert ∅ b.KK) (h₃ : K₃ ∈ insert ∅ b.KK)
    (hQ : w.Term (w.Local !b.me) 6 Q) : w.Feasible (ρ ∪ H ∪ F ∪ (P ∪ K₁ ∪ K₂ ∪ K₃) ∪ Q) := by
  obtain ⟨F', T, sub, hF', hT⟩ := b.cover P hP K₁ h₁ K₂ h₂ K₃ h₃
  have hFF := hF.union hF'
  have hne : b.me ≠ !b.me := by simp
  -- The flagged literals of the two sheets and the neutral literals form one consistent term without colors.
  have term := ((hH.union hT fun _ _ => Ground.Local.not_clash_neutral).union hQ fun _ _ h h' =>
    h.elim (fun h => h.not_clash h' hne) fun h e => h'.not_clash_neutral h e.symm).mono (n' := w.κ₀)
    (P' := fun l => ∀ c, ¬w.HasColor c l) Subset.rfl (fun l h c => by
      rcases h with (h | h) | h
      exacts [h.uncolored, (h c).1, h.uncolored]) (by unfold Ground.κ₀; omega)
  -- That leaves ρ for this sheet, and at most sixteen output grids for the other.
  refine ⟨_, fun c => if c = b.me then ρ else F ∪ F', fun a => ?_, term, fun c => ?_⟩
  · have := @sub a
    cases b.me <;> simp only [mem_union, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at * <;> tauto
  · beta_reduce
    split_ifs with h
    · exact h ▸ hρ
    · obtain rfl : c = !b.me := Bool.eq_not_of_ne h
      exact w.real_terminal _ _ hFF.card_le hFF.of

end Pke.IndependentFactors.Noise
