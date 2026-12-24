import ThreeXors.IndependentFactors.QuadraticGenerator.ChoiceOfWindows
import ThreeXors.IndependentFactors.Share.IntersectionsInAllRounds

/-! # The basic windows are large

Lemma 21.30. A window is c-large if it contains the set of a consistent term of at most c literals (`Inside`). For the
windows of the items, wires, known tables and constituents, we record the number of literals, the codes from which they
come (`Stock`), and a label that satisfies them (`Held`). Two such terms can be combined if they use different codes or
if one label satisfies both, which is the rule (Intersection) of Section 21.4. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Finset Classical

section General
variable {Nd X : Type} {C : Codes} [Fintype X] [DecidableEq X] {σ : System Nd C X} {own : Lit Nd C → Prop}
  {ω : C.Label} {c c' : ℕ} {B T W W' : Finset X}

/-- Literals that one label satisfies do not conflict. -/
theorem apart_holds : Apart (Lit.Holds (Nd := Nd) ω) (Lit.Holds ω) := fun _ _ => Lit.not_clash_of_holds

/-- The set of all coordinates is large, by the empty term. -/
theorem Inside.top : Inside σ own c B univ := ⟨∅, .empty, subset_univ _⟩

/-- A window that is large in `T` stays large when both are intersected with the same set. -/
theorem Inside.inter_both (h : Inside σ own c T W) (B : Finset X) : Inside σ own c (B ∩ T) (B ∩ W) :=
  let ⟨L, hL, sub⟩ := h
  ⟨L, hL, (inter_assoc ..).subset.trans (inter_subset_inter_left sub)⟩

/-- Forgets the pool of a term and keeps the label that satisfies it. -/
theorem Inside.holds (h : Inside σ (Held own ω) c T W) : Inside σ (Lit.Holds ω) c T W :=
  h.mono inf_le_right le_rfl subset_rfl subset_rfl

/-- (Intersection) for two windows that are large at the same label. -/
theorem Inside.inter_holds (h : Inside σ (Lit.Holds ω) c T W) (h' : Inside σ (Lit.Holds ω) c' T W') :
    Inside σ (Lit.Holds ω) (c + c') T (W ∩ W') :=
  (h.inter h' apart_holds).mono (sup_idem _).le le_rfl subset_rfl subset_rfl

/-- (Transitivity) for two windows that are large at the same label. -/
theorem Inside.trans_holds (h : Inside σ (Lit.Holds ω) c B T) (h' : Inside σ (Lit.Holds ω) c' T W) :
    Inside σ (Lit.Holds ω) (c + c') B W :=
  (h.trans h' apart_holds).mono (sup_idem _).le le_rfl subset_rfl subset_rfl

end General

namespace Quad

section Stock
variable {Nd : Type} {C : Codes} {b : ℕ} {S S' : Finset (Option Use)}

/-- The code to which a region code, bipartition or partition of the template belongs, or `none` for those of the
stages. -/
def sort : (template C b).Region ⊕ (template C b).Plain ⊕ (template C b).Part → Option Use
  | .inl (.inl r) => some r.1
  | .inr (.inr u) => some u
  | _ => none

/-- The pool of the codes in `S`, where `none` stands for all stages of the sharing (Definition 21.26). -/
def Stock (S : Finset (Option Use)) (l : Lit Nd (template C b)) : Prop := ∃ v, source l = some v ∧ sort v ∈ S

theorem Stock.mono (h : S ⊆ S' := by decide) : Stock (Nd := Nd) (C := C) (b := b) S ≤ Stock S' :=
  fun _ ⟨v, e, hv⟩ => ⟨v, e, h hv⟩

/-- Disjoint sets of codes have non-conflicting pools. -/
theorem apart_stock (h : Disjoint S S' := by decide) : Apart (Stock (Nd := Nd) (C := C) (b := b) S) (Stock S') :=
  apart_of_source fun _ _ ⟨_, e, hv⟩ ⟨_, e', hv'⟩ eq =>
    disjoint_left.1 h hv (Option.some.inj (e.symm.trans (eq.trans e')) ▸ hv')

/-- The pool of one code lies in the pool of any set that contains it. -/
theorem own_code_le {u : Use} (h : some u ∈ S := by decide) : (code C b u).Own (Nd := Nd) ≤ Stock S := by
  rintro l (e | ⟨o, e⟩) <;> exact ⟨_, e, h⟩

/-- A label of the template fits each code with the sign that it has there (Definition 21.15). -/
theorem fits_label (j : C.Area) (sg : Use → Bool) (sf) (u : Use) : (code C b u).Fits (label b j sg sf) (sg u) :=
  ⟨rfl, fun _ => rfl⟩

end Stock

namespace Frame
variable {Nd J V Jx X : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X]
  {C : Codes} {b : ℕ} (Φ : Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd (template C b) X} (Λ : Levels σ)

/-- The label λ[k, a] of Definition 21.26. It has the signs `k` in the codes of the items and the gates, and the sign of
the side `a` in the other four. -/
def sideLabel (k : Signs) (a : Fin 2) : (template C b).Label :=
  Quad.label b Φ.area₀ (signs k (a = 1)) Fall.rightSign

variable {Φ} in
omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] in
/-- A window that is 40-large for any pool is allowed for Y₀. -/
theorem Short.of_inside {own : Lit Nd (template C b) → Prop} {c : ℕ} {W : Finset X} (h : Inside σ own c univ W)
    (hc : c ≤ 40 := by omega) : Φ.Short σ none W :=
  h.mono le_top hc subset_rfl subset_rfl

variable {Φ} in
omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] in
/-- A window that is 40-large at the label of a factor is allowed for that factor. -/
theorem Short.of_holds {t : Ty b} {a : Fin 2} {c : ℕ} {W : Finset X}
    (h : Inside σ (Lit.Holds (Φ.label t a)) c univ W) (hc : c ≤ 40 := by omega) : Φ.Short σ (some (t, a)) W :=
  h.mono le_rfl hc subset_rfl subset_rfl

/-- Lemma 21.16(a): the mask system of the whole tree is node-based. -/
theorem tree_is_node_based : NodeBased σ (Φ.tree lam Λ) := nodeBased_padTree σ J lam

section Codes
variable {sg : Use → Bool} {sf : ℕ × Option (Fin 4) → Bool} {u : Use} {a : Fin 2}

/-- Lemma 21.30(a): a window cut by a name is 4-large at any label that has the sign of its side in that code. -/
theorem inside_side (h : sg u = decide (a = 1)) (x c) : Inside σ (Held (Stock {some u}) (Quad.label b Φ.area₀ sg sf)) 4
    univ (pairWin (Φ.tree lam Λ) ∅ ((target σ u).side x) c a) := by
  have := (code C b u).inside_named σ (h ▸ fits_label Φ.area₀ sg sf u) x
  refine (Inside.pairWin (c := 2) ?_ (Φ.tree_is_node_based lam Λ) c).mono
    (inf_le_inf_right _ (own_code_le (mem_singleton_self _))) le_rfl subset_rfl subset_rfl
  fin_cases a <;> exact this

/-- Lemma 21.30(a): a left and a right window that are cut by different names have a 7-large intersection. -/
theorem inside_sides (u : Use) {x x'} (h : x ≠ x') (c c') : Inside σ (Stock {some u}) 7 univ
    (pairWin (Φ.tree lam Λ) ∅ ((target σ u).side x) c 0 ∩ pairWin (Φ.tree lam Λ) ∅ ((target σ u).side x') c' 1) :=
  (Inside.pairWin_inter (c := 3) (((code C b u).signed_target σ
    (ω := fun a => Quad.label b Φ.area₀ (fun _ => a = 1) Fall.rightSign) (fits_label ..) (fits_label ..)).cross _ _ h)
    (Φ.tree_is_node_based lam Λ) c c').mono (own_code_le (mem_singleton_self _)) le_rfl subset_rfl subset_rfl

/-- The window of an item is 4-large at any label that has the sign of its side in the code of the items. -/
theorem inside_item (i) (h : sg .item = decide (i.2.1 = 1)) :
    Inside σ (Held (Stock {some .item}) (Quad.label b Φ.area₀ sg sf)) 4 univ ((Φ.windows lam Λ).item i) :=
  Φ.inside_side lam Λ h ..

/-- Lemma 21.30(b): the window of a box of a gate is 8-large. -/
theorem inside_gateBox (g j) (h : sg .item = decide (g.1.2.1 = 1)) (h' : sg .gate = decide (a = 1)) :
    Inside σ (Held (Stock {some .item, some .gate}) (Quad.label b Φ.area₀ sg sf)) 8 univ
      ((Φ.windows lam Λ).cell (some (.inr (g, a, j)))) := by
  have wire (a : Fin 2) (h' : sg .gate = decide (a = 1)) := Φ.inside_side lam Λ (sf := sf) h'
    (Φ.name (Φ.wordWire (Φ.wordCm lam Λ)) (.inr g)) j
  fin_cases a
  · exact ((Φ.inside_item lam Λ g.1 h).inter (wire 0 h') (Apart.mono apart_stock inf_le_left inf_le_left)).mono
      (sup_le (inf_le_inf_right _ Stock.mono) (inf_le_inf_right _ Stock.mono)) le_rfl subset_rfl subset_rfl
  · exact (wire 1 h').mono (inf_le_inf_right _ Stock.mono) (by omega) subset_rfl subset_rfl

/-- Lemma 21.30(c): the window of the value of a wire is 4-large in the code of the items. -/
theorem inside_tag (x) : Inside σ (Stock {some .item}) 4 univ ((Φ.windows lam Λ).tag x) := by
  rcases x with _ | g
  · exact .top
  · exact (Φ.inside_item lam Λ (sg := fun _ => g.1.2.1 = 1) (sf := Fall.rightSign) g.1 rfl).mono inf_le_left le_rfl
      subset_rfl subset_rfl

variable {d d' : Cell V (Φ.Cm lam Λ) Jx × Wire V (Φ.Cm lam Λ) Jx}

/-- Lemma 21.30(c): for an owed term, the window of the value of its wire is 4-large at the signs of its box. -/
theorem inside_owed_tag (owed : Windows.Owed d) (a) :
    Inside σ (Held (Stock {some .item}) (Φ.sideLabel (boxSigns d.1) a)) 4 univ ((Φ.windows lam Λ).tag d.2) := by
  obtain ⟨_ | ⟨u, a', j⟩ | ⟨g, a', j⟩, x | g'⟩ := d
  any_goals exact .top
  · exact nomatch owed
  · exact Φ.inside_item lam Λ _ (by rw [owed.2]; fin_cases a' <;> rfl)
  · exact Φ.inside_item lam Λ _ (by rw [owed.2]; rfl)

/-- Lemma 21.30(d): the windows of a known table are 8-large at the signs of its box. -/
theorem inside_known (d be a) : Inside σ (Held (Stock {some .item, some .gate}) (Φ.sideLabel (boxSigns d.1) a)) 8
    univ ((Φ.windows lam Λ).debts.win d be) := by
  obtain ⟨_ | κ, x⟩ := d
  · exact .top
  dsimp only [Option.elim]
  split_ifs
  swap
  · exact .top
  obtain ⟨u, a', j⟩ | ⟨g, a', j⟩ := κ
  · exact (Φ.inside_item lam Λ (u, a'.rev, be) (by fin_cases a' <;> rfl)).mono (inf_le_inf_right _ Stock.mono)
      (by omega) subset_rfl subset_rfl
  · exact Φ.inside_gateBox lam Λ g be rfl (by fin_cases a' <;> rfl)

/-- Lemma 21.30(d): the window of the wire of an owed term and a window of any known table with the same signs have a
12-large intersection. -/
theorem inside_tag_inter (owed : Windows.Owed d) (same : boxSigns d'.1 = boxSigns d.1) (be a) :
    Inside σ (Held (Stock {some .item, some .gate}) (Φ.sideLabel (boxSigns d.1) a)) 12 univ
      ((Φ.windows lam Λ).tag d.2 ∩ (Φ.windows lam Λ).debts.win d' be) :=
  ((Φ.inside_owed_tag lam Λ owed a).inter (same ▸ Φ.inside_known lam Λ d' be a)
    (apart_holds.mono inf_le_right inf_le_right)).mono (sup_le (inf_le_inf_right _ Stock.mono) le_rfl) le_rfl
    subset_rfl subset_rfl

omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] in
/-- The target of each code other than those of the items and the gates is signed (Definition 21.15) for the two labels
`sideLabel k`. -/
theorem target_is_signed (k : Signs) (h : ∀ s, signs k s u = s) :
    (target σ u).Signed σ (code C b u).Own (Φ.sideLabel k) :=
  (code C b u).signed_target σ (h false ▸ fits_label ..) (h true ▸ fits_label ..)

end Codes

/-- Different pairs of a component and a product of its pad get different pad names. -/
theorem padName_injective {α : Type} {l : ℕ} (c : Naming α C.Chunk l) (hl : l ≤ 8 * Φ.m := by omega) :
    Function.Injective (Φ.padName lam Λ c).uncurry :=
  Φ.name_injective (c.prod (Φ.wordNode lam Λ)) Φ.le_len

/-- The pool of the code that the opening uses at strings of even (`false`) or odd length. -/
def openingPool (s : Bool) : Lit Nd (template C b) → Prop := (code C b (if s then .odd else .even)).Own

omit [Fintype Nd] in
/-- Both pools of the opening lie in the pool of any set that contains its two codes. -/
theorem openingPool_le_stock {S : Finset (Option Use)} (h : some .even ∈ S ∧ some .odd ∈ S := by decide) :
    openingPool (Nd := Nd) (C := C) (b := b) false ⊔ openingPool true ≤ Stock S :=
  sup_le (own_code_le h.1) (own_code_le h.2)

/-- Lemma 21.30(e): the opening satisfies the hypotheses of Lemma 21.18. -/
theorem along_good (k : Signs) : (Φ.along lam Λ).Good σ openingPool (Φ.sideLabel k) where
  tree := Φ.tree_is_node_based lam Λ
  scratch s := by cases s <;> exact Φ.target_is_signed k fun _ => rfl
  apart := (apart_stock (S := {some .even}) (S' := {some .odd})).mono own_code_le own_code_le
  home := Φ.name_injective ((Φ.wordCell (Φ.wordCm lam Λ)).prod Φ.wordBits) Φ.le_len
  name := Φ.padName_injective lam Λ _

omit [Fintype Nd] [Fintype V] [Fintype Jx] in
/-- The code that cuts the product of a wire is that of the input wires or that of the gates. -/
theorem own_wire_le {Cm : Type} (x : Wire V Cm Jx) {S : Finset (Option Use)}
    (h : some .input ∈ S ∧ some .gate ∈ S := by decide) : (code C b (wireUse x)).Own (Nd := Nd) ≤ Stock S := by
  cases x
  exacts [own_code_le h.1, own_code_le h.2]

/-- The copy of the unknown terms satisfies the conditions that make its remainders thin: its names are injective, and
the intermediate code differs from the codes of the opening and of the wires. -/
theorem joining_good (k : Signs) : (Φ.joining lam Λ).Good σ (openingPool false ⊔ openingPool true)
    (fun _ => (code C b .join).Own) (fun d => (code C b (wireUse d.2)).Own) (Φ.sideLabel k) (Φ.sideLabel k) where
  tree := Φ.tree_is_node_based lam Λ
  pairs := (Φ.along_good lam Λ k).pairsInside (Φ.wireBits _).injective
  scratch _ := Φ.target_is_signed k fun _ => rfl
  short _ := Code.short_target ..
  apart₁ _ := (apart_stock (S := {some .join}) (S' := {some .even, some .odd})).mono own_code_le openingPool_le_stock
  apart₂ d := (apart_stock (S := {some .input, some .gate}) (S' := {some .join})).mono (own_wire_le d.2) own_code_le
  debt _ _ _ := Prod.ext
  home _ _ _ e := Φ.name_injective _ Φ.le_len e
  nameA := Φ.padName_injective lam Λ _
  nameB := Φ.padName_injective lam Λ _
  name := Φ.padName_injective lam Λ _

omit [Fintype Nd] in
/-- The descent data are distinct below `b`: the stages have different region codes and bipartitions. -/
theorem stage_sources_distinct : (Φ.fall lam Λ).Distinct b := by
  have inj {i i' : ℕ} (h : i < b) (h' : i' < b) (e : Fin.ofNat (b + 1) i = Fin.ofNat (b + 1) i') : i = i' := by
    simpa [Fin.ext_iff, Nat.mod_eq_of_lt (h.trans b.lt_succ_self), Nat.mod_eq_of_lt (h'.trans b.lt_succ_self)] using e
  rintro ⟨i, _ | r⟩ h ⟨i', _ | r'⟩ h' e <;> simp only [Fall.src, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    reduceCtorEq] at e
  exacts [Prod.ext (inj h h' e) rfl, Prod.ext (inj h h' e.1) (congrArg some e.2)]

omit [Fintype Nd] in
/-- The sharing uses only literals from the pool of the stages. -/
theorem ownBelow_le : (Φ.fall lam Λ).OwnBelow b ≤ Stock {none} := by
  rintro l ⟨⟨i, _ | r⟩, -, e⟩ <;> exact ⟨_, e, mem_singleton_self _⟩

omit [Fintype Nd] in
/-- A label of the template with the sign pattern `sf` satisfies the literals of that pattern. -/
theorem stage_pattern_le (sg sf) : (Φ.fall lam Λ).Held b sf ≤ Held (Stock {none}) (Quad.label b Φ.area₀ sg sf) := by
  refine le_inf (inf_le_left.trans (Φ.ownBelow_le lam Λ)) ?_
  rintro l ⟨⟨i, hi, e⟩, h⟩
  have key : (∃ i', i'.1 < b ∧ (Φ.fall lam Λ).src i' = (Φ.fall lam Λ).src i ∧ sf i') ↔ sf i :=
    ⟨fun ⟨_, hi', e, s⟩ => Φ.stage_sources_distinct lam Λ hi' hi e ▸ s, fun s => ⟨i, hi, rfl, s⟩⟩
  have val : (Fin.ofNat (b + 1) i.1 : ℕ) = i.1 := Nat.mod_eq_of_lt (hi.trans b.lt_succ_self)
  obtain ⟨i, _ | r⟩ := i <;> cases l <;> cases e
  · exact (congrArg (fun n => sf (n, none)) val).trans ((Bool.eq_iff_iff.2 (decide_eq_true_iff.trans key)).symm.trans h)
  · exact ⟨h.1, (congrArg (fun n => sf (n, some r)) val).trans
      ((Bool.eq_iff_iff.2 (decide_eq_true_iff.trans key)).symm.trans h.2)⟩

/-- Lemma 21.30(f), from Theorem 20.26. The remainders of the sharing are 15-large, apart from cross terms between input
wires. Its right windows are 5-large at the right pattern, and its left windows are 12-large at the left pattern of
their mark. -/
theorem share_windows_large (top : Λ.B = b + 1) {sg : Use → Bool} (h : sg .input = true) :
    (Φ.share lam Λ).Covered (fun _ => ()) (Inside σ (Stock {none, some .input}) 15 univ)
      (Inside σ (Held (Stock {none}) (Quad.label b Φ.area₀ sg Fall.rightSign)) 5 univ)
      fun κ => Inside σ (Held (Stock {none, some .input}) (Quad.label b Φ.area₀ sg (Fall.leftSign κ))) 12 univ := by
  -- The right windows of the shared products are 4-large in the code of the input wires.
  have right (sf j) : Inside σ (Held (Stock {some .input}) (Quad.label b Φ.area₀ sg sf)) 4 univ
    ((Φ.windows lam Λ).inputs.β j) := Φ.inside_side lam Λ (u := .input) (a := 1) h ..
  have below := Φ.ownBelow_le lam Λ
  have held := Φ.stage_pattern_le lam Λ sg
  -- Theorem 20.26 gives sets that are large in the pool of the stages, either outright or inside such a window. In the
  -- second case use (Transitivity).
  refine ((Φ.fall lam Λ).covered_fall _ _ top (Φ.stage_sources_distinct lam Λ)
    ((Φ.width_le_len lam Λ).trans Φ.len_le)).mono ?_
    (fun W hW => hW.mono (held _) le_rfl subset_rfl subset_rfl) ?_
  · rintro W (hW | ⟨j, hW⟩)
    · exact hW.mono (below.trans Stock.mono) le_rfl subset_rfl subset_rfl
    · exact ((right Fall.rightSign j).trans hW (Apart.mono apart_stock inf_le_left below)).mono
        (sup_le (inf_le_left.trans Stock.mono) (below.trans Stock.mono)) (by omega) subset_rfl subset_rfl
  · rintro κ W (hW | ⟨j, hW⟩)
    · exact hW.mono ((held _).trans (inf_le_inf_right _ Stock.mono)) le_rfl subset_rfl subset_rfl
    · exact ((right (Fall.leftSign κ) j).trans hW (Apart.mono apart_stock inf_le_left (inf_le_left.trans below))).mono
        (sup_le (inf_le_inf_right _ Stock.mono) ((held _).trans (inf_le_inf_right _ Stock.mono))) (by omega)
        subset_rfl subset_rfl

end Frame

end Quad

end Pke.IndependentFactors
