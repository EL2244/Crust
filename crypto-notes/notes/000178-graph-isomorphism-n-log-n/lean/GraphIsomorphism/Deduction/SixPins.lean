import GraphIsomorphism.Deduction.Complement
import GraphIsomorphism.Deduction.Trials

/-!
# Six pins always achieve something (Lemma 7.8)

At an obstruction some 3-cycle is forbidden, and this shows on two parts. Pin five points `σ` around the cycle, and one
in the other part to hold it in place. If the pattern still occurs everywhere and the obstruction has not been halved,
then the action on the unread points reveals how `σ` is permuted. For an element of `Y` that fixes all unread points
preserves `x` on the whole obstruction, and if it moved `σ`, commutators would turn it into the forbidden cycle.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv Finset MulAction PermGroups Pointwise

variable {V Ω X L : Type} [MulAction (Perm V) Ω] [MulAction (Perm V) X] [DecidableEq X] [DecidableEq Ω] [Fintype Ω]

/-- The signs of progress that the algorithm looks for, when a trial has stopped at the orbit of `p`: this orbit has
half the size of `O`, or the unread points reveal how five of the new pins are permuted. -/
def Pattern.Progress (P : Pattern V Ω X) (parts : Finset (Finset X)) (O : Finset Ω) (N : Finset X) (p : Ω) : Prop :=
  2 * #(orb P.group p) ≤ #O ∨
    ∃ b ∈ N, ∃ Δ ∈ parts, N.erase b ⊆ Δ ∧ #(N.erase b) = 5 ∧ P.Reveals (O \ P.window) (N.erase b)

/-- The ways to pin six more points, or all that are left. -/
def choices (parts : Finset (Finset X)) (T : Finset X) : Finset (Finset X) :=
  (ground parts \ T).powersetCard (min 6 #(ground parts \ T))

theorem card_le_six {parts : Finset (Finset X)} {T N : Finset X} (h : N ∈ choices parts T) : #N ≤ 6 :=
  (mem_powersetCard.1 h).2.trans_le (min_le_left ..)

theorem card_choices_le {parts : Finset (Finset X)} {T : Finset X} (pos : 0 < #(ground parts)) :
    #(choices parts T) ≤ #(ground parts) ^ 6 :=
  (card_powersetCard ..).trans_le <| (Nat.choose_le_pow ..).trans <|
    (Nat.pow_le_pow_left (card_le_card sdiff_subset) _).trans (Nat.pow_le_pow_right pos (min_le_left ..))

variable {I : Instance V Ω L} {parts : Finset (Finset X)} {P P' : Pattern V Ω X} {O : Finset Ω} {N σ Δ Δ' : Finset X}

omit [Fintype Ω] in
/-- When everything is pinned, a pattern that occurs everywhere cannot have read an obstruction. -/
theorem Trial.not_obstructs (h : Trial I parts P O (ground parts \ P.pins) P') (all : P'.Everywhere parts)
    (read : O ⊆ P'.window) : ¬Obstructs I parts P O := by
  refine not_not.2 (forall_mem_free.2 fun Δ hΔ c hc => ?_)
  obtain ⟨g, hg, eq⟩ := all Δ hΔ c (hc.mono sdiff_subset)
  obtain ⟨hg, letters⟩ := h.new.listX.sound g hg
  rw [h.pins_eq, forall_mem_union] at eq
  have mem := h.old.mem_group.2
    ⟨hg, fun z hz => (eq.1 z hz).trans (hc.apply_of_notMem (by simp [hz])), fun p hp => letters p (h.subset hp)⟩
  exact ⟨g, ⟨mem, fun _ => h.invariant.smul_mem_iff mem, fun p hp => letters p (read hp)⟩,
    by simpa only [ground_free] using eq.2⟩

variable [Coded X]

omit [Fintype Ω] in
/-- `Y` induces the 3-cycles of `σ` without moving anything else in the parts that it leaves in place: bring an element
into `Q`, and square it. -/
theorem Trial.induces_on_parts (h : Trial I parts P O N P') (sub : σ ⊆ N) (all : Induces (shufflers I P P' σ) σ σ)
    {U : Finset X} (stay : ∀ z ∈ U, ∃ Δ ∈ parts, z ∈ Δ ∧ ∀ g ∈ shufflers I P P' σ, g • Δ = Δ) :
    Induces (shufflers I P P' σ) σ U := fun c hc => by
  obtain ⟨root, hroot, square⟩ := hc.exists_square
  obtain ⟨g, hg, eq⟩ := all root hroot
  have pins : Invariant (shufflers I P P' σ) P'.pins := fun g hg z hz => by
    by_cases hσ : z ∈ σ
    · exact h.pins_eq ▸ mem_union_right _ (sub (mem_stabilizer_finset'.1 hg.2 hσ))
    · rwa [(mem_fixing.1 hg.1).2 z (mem_sdiff.2 ⟨hz, hσ⟩)]
  obtain ⟨n, hn, straight⟩ := h.new.alternates.exists_mul_mem_complement h.new.separate
    (invariant_free (h.old.invariant_parts.mono Trial.shufflers_le) pins g hg)
  obtain ⟨hn, fixes⟩ := mem_fixing.1 (h.le_shufflers sub (fixing_le hn))
  have mem := mul_mem hg hn
  refine ⟨g * n * (g * n), mul_mem mem mem, fun z hz => ?_⟩
  by_cases hσ : z ∈ σ
  · simp only [mul_smul, fixes z hσ, eq z hσ, fixes _ (hroot.apply_mem hσ), eq _ (hroot.apply_mem hσ), square]
  rw [hc.apply_of_notMem hσ, mul_smul]
  by_cases pinned : z ∈ P'.pins
  · simp only [(mem_fixing.1 mem.1).2 z (mem_sdiff.2 ⟨pinned, hσ⟩)]
  obtain ⟨Δ, hΔ, hz, stays⟩ := stay z hz
  exact smul_smul_of_mem_complement straight (sdiff_mem_free hΔ)
    (by rw [smul_finset_sdiff, stays _ mem, pins.smul_eq mem]) (mem_sdiff.2 ⟨hz, pinned⟩)

/-- The heart of Lemma 7.8: if the unread points do not reveal `σ`, then no 3-cycle of `σ` is forbidden on the two
parts. -/
theorem Trial.induces_of_not_reveals {b : X} (h : Trial I parts P O (insert b σ) P') (one : P'.LeavesOne O)
    (all : P'.Everywhere parts) (hΔ : Δ ∈ parts) (hΔ' : Δ' ∈ parts) (inside : σ ⊆ Δ) (five : #σ = 5) (hb : b ∈ Δ')
    (new : b ∉ σ) (hidden : ¬P'.Reveals (O \ P'.window) σ) : Induces (aut P.group O I.x) σ (Δ ∪ Δ') := by
  have sub := subset_insert b σ
  have onσ := h.induces_shufflers one sub all hΔ inside
  have invσ : Invariant (shufflers I P P' σ) σ := fun _ hg _ hz => mem_stabilizer_finset'.1 hg.2 hz
  have permutes := h.old.invariant_parts.mono (Trial.shufflers_le (I := I) (P' := P') (σ := σ))
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #σ by omega)
  have stays (g) (hg : g ∈ shufflers I P P' σ) : g • Δ = Δ :=
    h.old.giant.separate.smul_eq hΔ (permutes g hg Δ hΔ) (inside ha) (inside (invσ g hg a ha))
  have stays' (g) (hg : g ∈ shufflers I P P' σ) : g • Δ' = Δ' :=
    h.old.giant.separate.smul_eq hΔ' (permutes g hg Δ' hΔ') hb
      (by rwa [(mem_fixing.1 hg.1).2 b (by simp [h.pins_eq, new])])
  have onParts : Induces (shufflers I P P' σ) σ (Δ ∪ Δ') := h.induces_on_parts sub onσ
    (forall_mem_union.2 ⟨fun z hz => ⟨Δ, hΔ, hz, stays⟩, fun z hz => ⟨Δ', hΔ', hz, stays'⟩⟩)
  -- The normal subgroup that fixes the unread points induces all of `Alt(σ)`,
  have normal (g) (hg : g ∈ shufflers I P P' σ) (m) (hm : m ∈ fixing (shufflers I P P' σ) (O \ P'.window)) :=
    h.invariant_unread.conj_mem_fixing hg hm
  have still := onσ.normal five.ge normal (invσ.mono fixing_le) (mt (h.reveals_iff one sub).2 hidden)
  have invParts : Invariant (shufflers I P P' σ) (Δ ∪ Δ') :=
    .union (fun g hg _ hz => mem_stabilizer_finset'.1 (stays g hg) hz) fun g hg _ hz =>
      mem_stabilizer_finset'.1 (stays' g hg) hz
  refine (still.commutator (M := fixing (shufflers I P P' σ) (O \ P'.window)) onParts five.ge Subset.rfl
    (inside.trans subset_union_left) (invParts.mono fixing_le) invσ fun m hm g hg => by
      simpa only [commutatorElement_def, mul_assoc] using mul_mem hm (normal g hg _ (inv_mem hm))).mono
    (fun m hm => ?_) subset_union_right
  -- and it preserves `x` on all of `O`: on the part that has been read, and on the rest because nothing moves there.
  obtain ⟨hm, fixes⟩ := mem_fixing.1 hm
  refine ⟨Trial.shufflers_le hm, fun _ => h.invariant.smul_mem_iff (Trial.shufflers_le hm), fun p hp => ?_⟩
  by_cases read : p ∈ P'.window
  · exact (fixing_le hm.1).2.2 p read
  · rw [fixes p (mem_sdiff.2 ⟨hp, read⟩)]

/-- **Lemma 7.8, first half.** For some choice of six pins, the trial ends with a pattern that does not occur
everywhere, or with a sign of progress. -/
theorem Admissible.exists_choice (h : Admissible I parts P) (obstructs : Obstructs I parts P O)
    (room : #parts = 1 ∨ ∀ Δ ∈ parts, #parts + 5 ≤ #(Δ \ P.pins)) :
    ∃ N ∈ choices parts P.pins, ∀ P' stop, Trial I parts P O N P' → Stopped I parts O P' stop → P'.Everywhere parts →
      ∃ p, stop = some p ∧ P'.Progress parts O N p := by
  by_cases few : #(ground parts \ P.pins) ≤ 6
  · -- If at most six points are left, pin them all. Then nothing can obstruct the reading.
    refine ⟨_, mem_powersetCard.2 ⟨Subset.rfl, (min_eq_right few).symm⟩, fun P' stop trial stopped all => ?_⟩
    exfalso
    obtain _ | p := stop
    · exact trial.not_obstructs all stopped obstructs
    refine stopped.2.1 (forall_mem_free.2 fun Δ hΔ c ⟨a, ha, _⟩ => ?_)
    have := subset_ground hΔ (mem_sdiff.1 ha).1
    simp [trial.pins_eq, this] at ha
  replace room (Δ) (hΔ : Δ ∈ parts) : #parts + 5 ≤ #(Δ \ P.pins) := room.elim (fun single => by
    obtain ⟨Δ, rfl⟩ := card_eq_one.1 single
    obtain rfl := mem_singleton.1 hΔ
    rw [ground, singleton_biUnion] at few
    omega) fun room => room Δ hΔ
  -- By Lemma 7.2, some 3-cycle `c` of a part `Δ` is forbidden already on `Δ ∪ Δ'`.
  obtain ⟨Δ, hΔ, Δ', hΔ', c, hc, forbidden⟩ : ∃ Δ ∈ parts, ∃ Δ' ∈ parts, ∃ c, IsCycleIn (Δ \ P.pins) c ∧
      ¬∃ g ∈ aut P.group O I.x, ∀ z ∈ Δ ∪ Δ', g • z = c z := by
    by_contra none
    refine obstructs (alternates_of_two_parts (h.invariant_free.mono fun _ hg => hg.1)
      (forall_mem_free.2 fun Δ hΔ => (Nat.add_le_add_right card_image_le 5).trans (room Δ hΔ))
      (forall_mem_free.2 fun Δ hΔ => forall_mem_free.2 fun Δ' hΔ' => ?_))
    exact Induces.mono (U := Δ ∪ Δ') (fun c hc => not_not.1 fun no => none ⟨Δ, hΔ, Δ', hΔ', c, hc, no⟩) le_rfl
      (union_subset_union sdiff_subset sdiff_subset)
  -- Pin five points `σ` around `c`, and one point `b` of `Δ'`.
  have := card_pos.2 ⟨Δ, hΔ⟩
  obtain ⟨σ, hc, inside, five⟩ : ∃ σ, IsCycleIn σ c ∧ σ ⊆ Δ \ P.pins ∧ #σ = 5 := by
    obtain ⟨a, ha, b, hb, d, hd, rest⟩ := hc
    obtain ⟨σ, sub, more⟩ := exists_subsuperset_card_eq (s := {a, b, d}) (t := Δ \ P.pins) (n := 5)
      (insert_subset ha (insert_subset hb (singleton_subset_iff.2 hd))) (card_le_three.trans (by omega))
      (by have := room Δ hΔ; omega)
    exact ⟨σ, ⟨a, sub (by simp), b, sub (by simp), d, sub (by simp), rest⟩, more⟩
  obtain ⟨b, hb, new⟩ := exists_mem_notMem_of_card_lt_card (s := σ) (t := Δ' \ P.pins) (by have := room Δ' hΔ'; omega)
  refine ⟨insert b σ, mem_powersetCard.2 ⟨insert_subset (sdiff_subset_sdiff (subset_ground hΔ') Subset.rfl hb)
    (inside.trans (sdiff_subset_sdiff (subset_ground hΔ) Subset.rfl)), by rw [card_insert_of_notMem new]; omega⟩,
    fun P' stop trial stopped all => ?_⟩
  replace inside := inside.trans sdiff_subset
  -- Unless the obstruction has been halved, the unread points reveal `σ`, since `c` is forbidden.
  have reveals (one : P'.LeavesOne O) : P'.Reveals (O \ P'.window) σ := not_not.1 fun hidden =>
    forbidden (trial.induces_of_not_reveals one all hΔ hΔ' inside five (mem_sdiff.1 hb).1 new hidden c hc)
  obtain _ | p := stop
  · -- With nothing left unread, nothing could reveal `σ`.
    have empty : O \ P'.window = ∅ := sdiff_eq_empty_iff_subset.2 stopped
    have one : P'.LeavesOne O := by simp [Pattern.LeavesOne, empty]
    obtain ⟨g, hg, eq⟩ := trial.induces_shufflers one (subset_insert b σ) all hΔ inside c hc
    obtain ⟨a, ha, a', -, d, -, ne, ad, ad', rfl⟩ := hc
    have := (trial.reveals_iff one (subset_insert b σ)).1 (reveals one) g (mem_fixing.2 ⟨hg, by simp [empty]⟩) a ha
    simp [eq a ha, Perm.threeCycle_apply ne ad ad', ne.symm] at this
  · refine ⟨p, rfl, or_iff_not_imp_left.2 fun large => ⟨b, mem_insert_self .., Δ, hΔ, ?_⟩⟩
    rw [erase_insert new]
    exact ⟨inside, five, reveals fun q hq => by have := stopped.2.2 q hq; omega⟩

end GraphIsomorphism.Deduction
