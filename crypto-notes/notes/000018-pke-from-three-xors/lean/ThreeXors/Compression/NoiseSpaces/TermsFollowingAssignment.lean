import ThreeXors.Compression.NoiseSpaces.ComponentsOfFrameWindows

/-! # Anchored sets

Section 24.8. The remainders inside a noise factor are absorbed by its table t, so each of their windows must contain
the set of a base term. Such a window is an intersection of several sets. We fix one label, and find in each set a term
that this label satisfies, apart from safe literals. The set is then called anchored (`Ground.Holds`). These terms never
conflict, so an intersection of anchored sets is anchored, and it contains the set of a base term as long as the
literals are few (`Holds.exists_isBase`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Noise

open Finset Keys BiasedNoise

variable {Nd : Type} {C : Codes} {X A : Type} [Fintype X] [DecidableEq X] [DecidableEq A]

/-- A sign choice (Definition 24.38): a region, and a sign for each chunk. It selects a consistent set of literals in a
region code. -/
structure Signs (C : Codes) : Type where
  /-- The chosen region. -/
  area : C.Area
  /-- The sign of each chunk. -/
  sign : C.Chunk → Bool

/-- The sign choice that takes the first region and gives every chunk the sign `s`. -/
noncomputable def Signs.const (s : Bool) : Signs C := ⟨r₀ C, fun _ => s⟩

/-- The sign that the choice gives to a chunk string. -/
def Signs.at (m : Signs C) (z : C.Area → C.Chunk) : Bool := m.sign (z m.area)

/-- The label `ω` makes the choice `m` in the region code `r`. -/
def Signs.Fits (m : Signs C) (r : C.Region) (ω : C.Label) : Prop := ω.area r = m.area ∧ ω.half r m.area = m.sign

/-- A label that makes a choice satisfies the literals that it selects. -/
theorem Signs.Fits.holds {m : Signs C} {r ω} (h : m.Fits r ω) (a) : (.reg (m.sign a) r m.area a : Lit Nd C).Holds ω :=
  ⟨h.1, congrFun h.2 a⟩

/-- Lemma 24.40(a): any two chunk strings are separated by a sign choice, in a region where they differ. -/
theorem Signs.exists_separating_choice {z z' : C.Area → C.Chunk} (h : z ≠ z') :
    ∃ m : Signs C, m.at z = false ∧ m.at z' = true := by
  classical
  exact ⟨⟨firstDifference z z', fun a => decide (a = z' (firstDifference z z'))⟩,
    decide_eq_false (firstDifference_ne h), decide_eq_true rfl⟩

/-- The sign of a helper tag (Definition 24.34), which is positive only for a positive half. -/
def Form.sign : Form → Bool
  | .half s => s
  | _ => false

namespace Ground

variable (w : Ground Nd C X A) (c : Bool) (𝔰 : Srt) (ω : C.Label)

/-- The (𝔰, λ)-literals of Definition 24.38, for the label `ω`: nodes, factor literals of the sort that `ω` satisfies,
and safe literals of the helpers of other variants. -/
def SignedLit (l : Lit Nd C) : Prop :=
  (∃ ν, l = .node ν) ∨ (w.flagOf l = some (c, some 𝔰) ∧ l.Holds ω) ∨ ∃ h : Helper, h.1.1 ≠ 𝔰.1 ∧ w.Calm c h l

/-- The set `T` is (f, n)-anchored for the sort `𝔰` under the label `ω` (Definition 24.38). In the upper zone, it
contains the intersection of at most `f` output grids of the other sheet and `n` of the literals of `SignedLit`. -/
def Holds (f n : ℕ) (T : Finset X) : Prop :=
  ∃ F L, w.Terminals (!c) f F ∧ w.Term (w.SignedLit c 𝔰 ω) n L ∧ w.ztermSet (true, F ∪ L) ⊆ T

/-- The label matches the helper `h`: it satisfies the helper's primary literal. -/
def MatchesHelper (h : Helper) (ω : C.Label) : Prop := ((w.codes.high c h).cellLit none : Lit Nd C).Holds ω

variable {w c 𝔰 ω} {f f' n n' : ℕ} {T T' : Finset X} {l l' : Lit Nd C} {K lam : Finset A}

omit [DecidableEq A] in
theorem SignedLit.baseLit (h : w.SignedLit c 𝔰 ω l) : w.BaseLit c 𝔰 l := h.imp_right (.imp_left And.left)

omit [DecidableEq A] in
/-- Lemma 24.39(a): no two of these literals conflict. Either one label satisfies both, or both are safe, or their flags
differ. -/
theorem SignedLit.not_clash (h : w.SignedLit c 𝔰 ω l) (h' : w.SignedLit c 𝔰 ω l') : ¬l.Clash l' := by
  rcases h with ⟨_, rfl⟩ | ⟨h, k⟩ | ⟨_, e, h⟩
  · simp
  · rcases h' with ⟨_, rfl⟩ | ⟨-, k'⟩ | ⟨_, e', h'⟩
    exacts [by simp, Lit.not_clash_of_holds k k', not_clash_of_flagOf_ne h h'.flagOf_eq (by grind)]
  · rcases h' with ⟨_, rfl⟩ | ⟨h', -⟩ | ⟨_, -, h'⟩
    exacts [by simp, not_clash_of_flagOf_ne h.flagOf_eq h' (by grind), h.not_clash h']

omit [DecidableEq A] in
/-- **Lemma 24.40(b).** A label can be changed, on the upper codes of `h` and of the helper for the inputs of the same
sort only, so that it matches both helpers and makes prescribed choices in their codes. -/
theorem exists_label (ω₀ : C.Label) (h : Helper) (m : Signs C) (s : Bool) : ∃ ω : C.Label,
    w.MatchesHelper c h ω ∧ w.MatchesHelper c (h.1, false) ω ∧ m.Fits ((w.codes.high c h).region none) ω ∧
    (h.2 = true → (Signs.const s).Fits ((w.codes.high c (h.1, false)).region none) ω) ∧
    ∀ l : Lit Nd C, ¬(w.codes.high c h).Own l → ¬(w.codes.high c (h.1, false)).Own l → l.Holds ω₀ → l.Holds ω := by
  classical
  set κ := w.codes.high c h
  set κ' := w.codes.high c (h.1, false)
  -- Different helpers have different partitions and region codes.
  have part : κ'.part = κ.part → κ' = κ := fun e => congrArg _ (w.codes.high_part_inj c e)
  have region : h.2 = true → κ'.region none ≠ κ.region none := fun e e' =>
    Bool.false_ne_true ((congrArg Prod.snd (w.codes.high_inj c e')).trans e)
  -- Overwrite the label at these four sources.
  refine ⟨⟨fun r => if r = κ.region none then m.area else if r = κ'.region none then r₀ C else ω₀.area r,
    fun r => if r = κ.region none then fun _ => m.sign else if r = κ'.region none then fun _ _ => s else ω₀.half r,
    ω₀.plain, fun p => if p = κ.part then some (κ.cell none) else if p = κ'.part then some (κ'.cell none)
      else ω₀.cell p⟩, ?_, ?_, ?_, fun e => ?_, fun l e e' hl => ?_⟩
  · simp [MatchesHelper, Code.cellLit, Lit.Holds, κ]
  · change (ite _ _ _ = some (κ'.cell none) ↔ _)
    split_ifs with e
    · simp [part e]
    · simp
    · contradiction
  · simp [Signs.Fits]
  · simp [Signs.Fits, Signs.const, region e]
  -- A literal of neither code has another source, so it keeps its value.
  · simp only [Code.Own, not_or, not_exists] at e e'
    cases l with
    | node => trivial
    | reg s r j a =>
      have := e.2 none
      have := e'.2 none
      simp_all [source, Lit.Holds]
    | plain => exact hl
    | part s p i =>
      have := e.1
      have := e'.1
      simp_all [source, Lit.Holds]

theorem Holds.mono (h : w.Holds c 𝔰 ω f n T) (hT : T ⊆ T') : w.Holds c 𝔰 ω f n T' :=
  let ⟨F, L, hF, hL, sub⟩ := h
  ⟨F, L, hF, hL, sub.trans hT⟩

theorem Holds.of_le (h : w.Holds c 𝔰 ω f n T) (hf : f ≤ f' := by decide) (hn : n ≤ n' := by decide) :
    w.Holds c 𝔰 ω f' n' T :=
  let ⟨F, L, hF, hL, sub⟩ := h
  ⟨F, L, ⟨hF.of, hF.card_le.trans hf⟩, hL.mono Subset.rfl (fun _ => id) hn, sub⟩

/-- Lemma 24.39(b): the intersection of two sets that are anchored under the same label is anchored, and the counts
add. -/
theorem Holds.inter (h : w.Holds c 𝔰 ω f n T) (h' : w.Holds c 𝔰 ω f' n' T') :
    w.Holds c 𝔰 ω (f + f') (n + n') (T ∩ T') := by
  obtain ⟨F, L, hF, hL, sub⟩ := h
  obtain ⟨F', L', hF', hL', sub'⟩ := h'
  exact ⟨_, _, hF.union hF', (hL.union hL' fun _ _ => SignedLit.not_clash).mono Subset.rfl (fun _ => or_self_iff.1)
    le_rfl, subset_inter ((ztermSet_antitone (union_subset_union subset_union_left subset_union_left)).trans sub)
      ((ztermSet_antitone (union_subset_union subset_union_right subset_union_right)).trans sub')⟩

/-- Whether a set is anchored depends only on its part in the upper zone. -/
theorem Holds.of_upper (h : w.Holds c 𝔰 ω f n T) (hT : ∀ x ∈ T, x ∉ w.sys.low → x ∈ T') : w.Holds c 𝔰 ω f n T' :=
  let ⟨F, L, hF, hL, sub⟩ := h
  ⟨F, L, hF, hL, fun x hx => hT x (sub hx) (mem_zone_true.1 (mem_ztermSet.1 hx).1)⟩

/-- **Lemma 24.39(c).** An anchored set with at most two grids and `nB` literals contains the set of a base term. -/
theorem Holds.exists_isBase (h : w.Holds c 𝔰 ω f n T) (hn : n ≤ w.nB) (hf : f ≤ 2 := by decide) :
    ∃ β, w.IsBase c 𝔰 β ∧ w.ztermSet (true, β) ⊆ T :=
  let ⟨F, L, hF, hL, sub⟩ := h.of_le hf hn
  ⟨_, ⟨F, L, Subset.rfl, hF, hL.mono Subset.rfl (fun _ => SignedLit.baseLit) le_rfl⟩, sub⟩

/-- The same for at most 18 literals, for which every configuration has room. -/
theorem Holds.exists_isBase_of_le (h : w.Holds c 𝔰 ω f n T) (hf : f ≤ 2 := by decide) (hn : n ≤ 18 := by decide) :
    ∃ β, w.IsBase c 𝔰 β ∧ w.ztermSet (true, β) ⊆ T :=
  h.exists_isBase (hn.trans w.le_nB) hf

/-- Lemma 24.39(d): the whole set is anchored without any atoms. -/
theorem holds_univ : w.Holds c 𝔰 ω 0 0 univ := ⟨∅, ∅, .empty, .empty, subset_univ _⟩

/-- A window pair is anchored if its upper component is. -/
theorem Holds.of_upperComponent {W : WindowPair A} (h : w.Holds c 𝔰 ω f n (w.meet (W true))) :
    w.Holds c 𝔰 ω f n (w.winPairSet W) :=
  h.of_upper fun _ hx hz => (mem_winPairSet (mem_zone_true.2 hz)).2 hx

/-- An output grid of the other sheet is anchored under every label. -/
theorem holds_terminal {φ} (h : w.Terminal (!c) φ) : w.Holds c 𝔰 ω 1 0 (w.set φ) :=
  ⟨{φ}, ∅, ⟨by simpa, by simp⟩, .empty, ztermSet_subset_meet.trans (by simp)⟩

/-- An intersection of literals of `SignedLit` is anchored. There is no need to check that they are consistent. -/
theorem holds_meet (h : ∀ a ∈ K, ∃ l, a = w.lit l ∧ w.SignedLit c 𝔰 ω l) (card : #K ≤ n) :
    w.Holds c 𝔰 ω 0 n (w.meet K) := by
  have prop {l} (hl : w.lit l ∈ K) : w.SignedLit c 𝔰 ω l :=
    let ⟨_, e, h⟩ := h _ hl
    w.lit_inj e ▸ h
  exact ⟨∅, K, .empty, ⟨h, fun _ _ hl hl' => (prop hl).not_clash (prop hl'), card⟩,
    ztermSet_subset_meet.trans (by simp)⟩

theorem SignedLit.holds (h : w.SignedLit c 𝔰 ω l) : w.Holds c 𝔰 ω 0 1 (w.set (w.lit l)) :=
  meet_singleton (w := w) ▸ holds_meet (fun _ e => ⟨l, mem_singleton.1 e, h⟩) (card_singleton _).le

theorem UpperNodes.holds (h : w.UpperNodes n K) : w.Holds c 𝔰 ω 0 n (w.meet K) :=
  holds_meet (fun a ha => let ⟨ν, e, _⟩ := h.of a ha; ⟨_, e, .inl ⟨ν, rfl⟩⟩) h.card_le

/-- A factor literal of the sort is anchored under the labels that satisfy it. -/
theorem holds_real (h : w.flagOf l = some (c, some 𝔰)) (hω : l.Holds ω) : w.Holds c 𝔰 ω 0 1 (w.sys.real l) :=
  w.set_lit l ▸ SignedLit.holds (.inr (.inl ⟨h, hω⟩))

/-- A set of nodes and factor literals of the sort is anchored under the labels that satisfy it. -/
theorem holds_sys_meet {L : Finset (Lit Nd C)} (h : ∀ l ∈ L, (∃ ν, l = .node ν) ∨ w.flagOf l = some (c, some 𝔰))
    (hω : ∀ l ∈ L, l.Holds ω) (card : #L ≤ n) : w.Holds c 𝔰 ω 0 n (w.sys.meet L) := by
  refine (holds_meet (K := L.map ⟨w.lit, w.lit_inj⟩) (fun a ha => ?_) ((card_map _).trans_le card)).mono
    fun x hx => System.mem_meet.2 fun l hl => w.set_lit l ▸ mem_meet.1 hx _ (mem_map_of_mem _ hl)
  obtain ⟨l, hl, rfl⟩ := mem_map.1 ha
  exact ⟨l, rfl, (h l hl).imp_right fun e => .inl ⟨e, hω l hl⟩⟩

/-- The same for a term from the pool of the factor literals. -/
theorem holds_fresh {L : Finset (Lit Nd C)} (h : Fresh (w.flagOf · = some (c, some 𝔰)) n L)
    (hω : ∀ l ∈ L, l.Holds ω) : w.Holds c 𝔰 ω 0 n (w.sys.meet L) :=
  holds_sys_meet h.mem hω h.card_le

/-- The set S^s(z) in a region code of the sort is anchored if the label satisfies one of its literals. -/
theorem holds_coded {r : C.Region} (hr : w.codes.own (.inl r) = some (c, some 𝔰)) {s} {z : C.Area → C.Chunk} {j}
    (hω : (.reg s r j (z j) : Lit Nd C).Holds ω) : w.Holds c 𝔰 ω 0 1 (w.sys.coded s r z) :=
  (holds_real (l := .reg s r j (z j)) hr hω).mono (System.real_reg_subset_coded _ _ _ _)

section

variable {e s : Bool} {z : C.Area → C.Chunk}

/-- The case of the code c¹ of a helper of the sort. -/
theorem holds_highSet_of_lit {j} (hω : ((w.codes.high c (𝔰, e)).halfLit s none j (z j) : Lit Nd C).Holds ω) :
    w.Holds c 𝔰 ω 0 1 (w.highSet c s (𝔰, e) z) :=
  holds_coded (w.codes.own_high c (𝔰, e) none) hω

/-- A label that makes a sign choice in a helper's code anchors every chunk string, with the sign that the choice gives
it. -/
theorem holds_highSet {m : Signs C} (hω : m.Fits ((w.codes.high c (𝔰, e)).region none) ω) (h : m.at z = s) :
    w.Holds c 𝔰 ω 0 1 (w.highSet c s (𝔰, e) z) :=
  h ▸ holds_highSet_of_lit (j := m.area) (hω.holds _)

/-- A literal of the code c¹ of a helper of the sort is anchored under the labels that satisfy it. -/
theorem holds_highLit {a} (hω : ((w.codes.high c (𝔰, e)).halfLit s none (r₀ C) a : Lit Nd C).Holds ω) :
    w.Holds c 𝔰 ω 0 1 (w.set (w.highLit c s (𝔰, e) a)) :=
  SignedLit.holds (.inr (.inl ⟨flagOf_halfLit .., hω⟩))

/-- The primary part of a helper of the sort is anchored under the labels that match the helper. -/
theorem holds_primaryLit (hω : w.MatchesHelper c (𝔰, e) ω) : w.Holds c 𝔰 ω 0 1 (w.set (w.primaryLit c (𝔰, e))) :=
  SignedLit.holds (.inr (.inl ⟨flagOf_cellLit _, hω⟩))

/-- A safe literal of another variant is anchored under every label. -/
theorem Calm.holds {h : Helper} (hl : w.Calm c h l) (hh : h.1.1 ≠ 𝔰.1) : w.Holds c 𝔰 ω 0 1 (w.set (w.lit l)) :=
  SignedLit.holds (.inr (.inr ⟨h, hh, hl⟩))

/-- A factor core adds at most two nodes to the primary literal. -/
private theorem IsLaneCore.holds_of_primaryLit {h : Helper} (hlam : w.IsLaneCore c h lam)
    (hm : w.Holds c 𝔰 ω 0 1 (w.set (w.primaryLit c h))) : w.Holds c 𝔰 ω 0 3 (w.meet lam) :=
  let ⟨_, hK, sub⟩ := hlam
  (hm.inter hK.holds).mono (meet_insert (w := w) ▸ meet_antitone sub)

/-- Lemma 24.39(e): a factor core for a helper of the sort is anchored under the labels that match the helper. -/
theorem IsLaneCore.holds (hlam : w.IsLaneCore c (𝔰, e) lam) (hω : w.MatchesHelper c (𝔰, e) ω) :
    w.Holds c 𝔰 ω 0 3 (w.meet lam) :=
  hlam.holds_of_primaryLit (holds_primaryLit hω)

/-- A factor core for a helper of another variant is anchored under every label. -/
theorem IsLaneCore.holds_of_ne {h : Helper} (hlam : w.IsLaneCore c h lam) (hh : h.1.1 ≠ 𝔰.1) :
    w.Holds c 𝔰 ω 0 3 (w.meet lam) :=
  hlam.holds_of_primaryLit (Calm.holds (.inr rfl) hh)

/-- So is a coarse window of a helper of another variant. -/
theorem IsLaneCore.holds_coarse {h : Helper} (hlam : w.IsLaneCore c h lam) (hh : h.1.1 ≠ 𝔰.1) (a : C.Chunk) :
    w.Holds c 𝔰 ω 0 4 (w.winPairSet (w.coarse c h lam a)) := by
  refine .of_upperComponent ?_
  rw [coarse, meet_insert]
  exact (Calm.holds (.inl ⟨a, rfl⟩) hh).inter (hlam.holds_of_ne hh)

/-- **Lemma 24.39(f).** A helper tag is (1, 4)-anchored. Only a tag inside a half asks anything of the label, namely
that it match the helper for the inputs and satisfy the tag's literal. -/
theorem IsHTag.holds_of_lit {g t} (ht : w.IsHTag c (𝔰, e) g t) (hg : Avoids c 𝔰.1 g)
    (hω : ∀ s a lam a', t = .half s a lam a' → w.MatchesHelper c (𝔰, false) ω ∧
      ((w.codes.high c (𝔰, false)).halfLit s none (r₀ C) a' : Lit Nd C).Holds ω) :
    w.Holds c 𝔰 ω 1 4 (w.winPairSet (w.tagWin c (𝔰, e) t)) := by
  cases t with
  | none => exact .of_upperComponent (meet_empty (w := w) ▸ holds_univ.of_le)
  | final φ => exact .of_upperComponent (meet_singleton (w := w) ▸ (holds_terminal ht.2).of_le)
  | coarse h lam a => exact (ht.2.2.holds_coarse (hg h ht.2.1) a).of_le
  | half s a lam a' =>
    refine .of_upperComponent ?_
    rw [tagWin, meet_insert]
    exact ((holds_highLit (hω _ _ _ _ rfl).2).inter (ht.2.holds (hω _ _ _ _ rfl).1)).of_le

/-- For this it is enough that the label match the helper for the inputs and choose the sign of the tag in that helper's
code. -/
theorem IsHTag.holds {g t} (ht : w.IsHTag c (𝔰, e) g t) (hg : Avoids c 𝔰.1 g) (hω : w.MatchesHelper c (𝔰, false) ω)
    (hω' : e = true → (Signs.const t.form.sign).Fits ((w.codes.high c (𝔰, false)).region none) ω) :
    w.Holds c 𝔰 ω 1 4 (w.winPairSet (w.tagWin c (𝔰, e) t)) :=
  ht.holds_of_lit hg (by
    rintro s a lam a' rfl
    exact ⟨hω, (hω' ht.1).holds a'⟩)

end

end Ground

end Pke.IndependentFactors.Noise
