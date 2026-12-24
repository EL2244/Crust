import GraphIsomorphism.Deduction.Patterns

/-!
# Pinning more points and reading on

A trial pins some more points and then reads inside an invariant set `O`, smallest orbits first, until it has read all
of `O` or comes to an obstruction. Suppose that only an orbit with more than half of the points of `O` is left unread.
Then what has been read does not depend on the order of the new pins, so the occurrences of the pattern that permute the
new pins form a group. This is the group `Y` in the proof of Lemma 7.8.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Equiv Finset MulAction PermGroups Pointwise

variable {V Ω X L : Type} [MulAction (Perm V) Ω] [MulAction (Perm V) X] [DecidableEq X] [DecidableEq Ω]
  (I : Instance V Ω L) (parts : Finset (Finset X))

/-- Reading `O` would forbid a 3-cycle. -/
def Obstructs (P : Pattern V Ω X) (O : Finset Ω) : Prop := ¬Alternates (aut P.group O I.x) (free parts P.pins)

/-- `P'` arises from `P` by pinning the points of `N` and reading some of `O`. -/
structure Trial (P : Pattern V Ω X) (O : Finset Ω) (N : Finset X) (P' : Pattern V Ω X) : Prop where
  old : Admissible I parts P
  invariant : Invariant P.group O
  unpinned : N ⊆ ground parts \ P.pins
  new : Admissible I parts P'
  pins_eq : P'.pins = P.pins ∪ N
  subset : P.window ⊆ P'.window
  subset_union : P'.window ⊆ P.window ∪ O

/-- All of `O` has been read, or the orbit of the given point is a smallest unread one and is an obstruction. -/
def Stopped [Fintype Ω] (O : Finset Ω) (P : Pattern V Ω X) : Option Ω → Prop
  | none => O ⊆ P.window
  | some p => p ∈ O \ P.window ∧ Obstructs I parts P (orb P.group p) ∧
      ∀ q ∈ O \ P.window, #(orb P.group p) ≤ #(orb P.group q)

/-- The outcome of a trial that has been carried to its end: the last pattern, and where it stopped. -/
structure Tried [Fintype Ω] (P : Pattern V Ω X) (O : Finset Ω) (N : Finset X) (outcome : Pattern V Ω X × Option Ω) :
    Prop where
  trial : Trial I parts P O N outcome.1
  stopped : Stopped I parts O outcome.1 outcome.2

/-- Every unread orbit in `O` has more than half of its points. -/
def Pattern.LeavesOne [Fintype Ω] (P : Pattern V Ω X) (O : Finset Ω) : Prop :=
  ∀ p ∈ O \ P.window, #O < 2 * #(orb P.group p)

/-- The group `Y`: it preserves what has been read, permutes the pins in `σ`, and fixes the others. -/
def shufflers (P P' : Pattern V Ω X) (σ : Finset X) : Subgroup (Perm V) :=
  fixing (aut P.group P'.window I.x) (P'.pins \ σ) ⊓ stabilizer (Perm V) σ

/-- The test (7.5), in terms of what is stored: no occurrence that fixes every point of `U` permutes `σ`
nontrivially. -/
def Pattern.Reveals (P : Pattern V Ω X) (U : Finset Ω) (σ : Finset X) : Prop :=
  ∀ r ∈ P.inX, (∀ z ∈ P.pins \ σ, r • z = z) → r • σ = σ → (∃ b ∈ P.group, ∀ p ∈ U, b • p = r⁻¹ • p) →
    ∀ z ∈ σ, r • z = z

namespace Trial

variable {I parts} {P P' : Pattern V Ω X} {O U : Finset Ω} {N σ : Finset X} {g : Perm V} {p : Ω}

theorem group_le (h : Trial I parts P O N P') : P'.group ≤ P.group := fun _ hg =>
  h.old.mem_group.2 ⟨h.new.group_le hg, fun z hz => h.new.fixes hg z (h.pins_eq ▸ mem_union_left _ hz),
    fun p hp => h.new.preserves hg p (h.subset hp)⟩

theorem card_pins_le (h : Trial I parts P O N P') : #P'.pins ≤ #P.pins + #N := h.pins_eq ▸ card_union_le ..

omit [DecidableEq Ω] in
theorem shufflers_le : shufflers I P P' σ ≤ P.group := fun _ hg => (fixing_le hg.1).1

theorem le_shufflers (h : Trial I parts P O N P') (sub : σ ⊆ N) : P'.group ≤ fixing (shufflers I P P' σ) σ := by
  intro g hg
  have fixes (z) (hz : z ∈ σ) : g • z = z := h.new.fixes hg z (h.pins_eq ▸ mem_union_right _ (sub hz))
  refine mem_fixing.2 ⟨⟨mem_fixing.2 ⟨⟨h.group_le hg, (h.new.group_eq.le hg).2⟩, fun z hz => ?_⟩, ?_⟩, fixes⟩
  · exact h.new.fixes hg z (mem_sdiff.1 hz).1
  · exact mem_stabilizer_finset'.2 fun z hz => by rwa [fixes z hz]

theorem invariant_unread (h : Trial I parts P O N P') : Invariant (shufflers I P P' σ) (O \ P'.window) :=
  (h.invariant.mono shufflers_le).sdiff fun _ hg p => ((fixing_le hg.1).2.1 p).2

variable [Fintype Ω]

theorem orb_subset (h : Trial I parts P O N P') (hp : p ∈ O \ P'.window) : orb P'.group p ⊆ O \ P'.window :=
  ((h.invariant.mono h.group_le).sdiff h.new.invariant_window).orb_subset hp

/-- Only one orbit can have more than half of the points. -/
theorem orb_eq_unread (h : Trial I parts P O N P') (one : P'.LeavesOne O) (hp : p ∈ O \ P'.window) :
    orb P'.group p = O \ P'.window := by
  refine Subset.antisymm (h.orb_subset hp) fun q hq => ?_
  obtain ⟨r, hr⟩ := inter_nonempty_of_card_lt_card_add_card ((h.orb_subset hp).trans sdiff_subset)
    ((h.orb_subset hq).trans sdiff_subset) (by have := one p hp; have := one q hq; omega)
  rw [← orb_eq (mem_inter.1 hr).1, orb_eq (mem_inter.1 hr).2]
  exact mem_orb_self

/-- An occurrence that permutes the pins maps the window to itself. -/
theorem mem_aut (h : Trial I parts P O N P') (one : P'.LeavesOne O) (hg : g ∈ P.group)
    (pins : g ∈ stabilizer (Perm V) P'.pins) (letters : ∀ p ∈ P'.window, I.x (g • p) = I.x p) :
    g ∈ aut P.group P'.window I.x := by
  -- The unread orbit is too large to be mapped into the window.
  have large (p) (inside : ∀ b ∈ P'.group, g • b • p ∈ P'.window) : p ∈ P'.window := by
    by_contra out
    have hp : p ∈ O \ P'.window := by
      have := h.subset_union (inside 1 (one_mem _))
      rw [one_smul, (h.old.invariant_window.union h.invariant).smul_mem_iff hg] at this
      exact mem_sdiff.2 ⟨(mem_union.1 this).resolve_left fun hp => out (h.subset hp), out⟩
    have sub := (h.orb_subset hp).trans sdiff_subset
    obtain ⟨q, hq⟩ := inter_nonempty_of_card_lt_card_add_card sub
      ((smul_finset_subset_smul_finset sub).trans (h.invariant.smul_eq hg).subset)
      (by have := one p hp; rw [card_smul_finset]; omega)
    obtain ⟨_, hr, rfl⟩ := mem_smul_finset.1 (mem_inter.1 hq).2
    obtain ⟨b, hb, rfl⟩ := mem_orb.1 hr
    exact (mem_sdiff.1 (h.orb_subset hp (mem_inter.1 hq).1)).2 (inside b hb)
  -- So the conjugate of the group preserves the letters wherever it stays inside the window.
  have conjugate : P'.group.map (MulAut.conj g).toMonoidHom ≤ P'.group := by
    refine (h.new.readable.le_aut ?_ ?_).trans h.new.group_eq.ge
    · rintro _ ⟨b, hb, rfl⟩
      have hg := h.old.group_le hg
      refine mem_fixing.2 ⟨mul_mem (mul_mem hg (h.new.group_le hb)) (inv_mem hg), fun z hz => ?_⟩
      change (g * b * g⁻¹) • z = z
      rw [mul_smul, mul_smul, h.new.fixes hb _ (mem_stabilizer_finset'.1 (inv_mem pins) hz), smul_inv_smul]
    · refine (MulAction.surjective g).forall.2 fun p inside => ?_
      rintro _ ⟨b, hb, rfl⟩
      have hp := large p fun b hb => by simpa [mul_smul] using inside (g * b * g⁻¹) ⟨b, hb, rfl⟩
      change I.x ((g * b * g⁻¹) • g • p) = _
      rw [mul_smul, inv_smul_smul, mul_smul, letters _ (h.new.invariant_window b hb p hp), h.new.preserves hb p hp,
        letters p hp]
  refine ⟨hg, mem_stabilizer_finset.1 (inv_mem_iff.1 (mem_stabilizer_finset'.2 fun p hp => large _ fun b hb => ?_)),
    letters⟩
  simpa only [mul_smul] using h.new.invariant_window (g * b * g⁻¹) (conjugate ⟨b, hb, rfl⟩) p hp

/-- `Y` consists of all the occurrences of the pattern in `x` that permute `σ` and fix the other pins. -/
theorem mem_shufflers (h : Trial I parts P O N P') (one : P'.LeavesOne O) (sub : σ ⊆ N) :
    g ∈ shufflers I P P' σ ↔ g ∈ isos I.group P'.window I.x I.x ∧ (∀ z ∈ P'.pins \ σ, g • z = z) ∧ g • σ = σ := by
  refine ⟨fun hg => ⟨⟨h.old.group_le (fixing_le hg.1).1, (fixing_le hg.1).2.2⟩, (mem_fixing.1 hg.1).2, hg.2⟩, ?_⟩
  rintro ⟨⟨hg, letters⟩, fixes, permutes⟩
  refine ⟨mem_fixing.2 ⟨h.mem_aut one ?_ (mem_stabilizer_finset'.2 fun z hz => ?_) letters, fixes⟩, permutes⟩
  · refine h.old.mem_group.2 ⟨hg, fun z hz => fixes z ?_, fun p hp => letters p (h.subset hp)⟩
    exact mem_sdiff.2 ⟨h.pins_eq ▸ mem_union_left _ hz, fun hσ => (mem_sdiff.1 (h.unpinned (sub hσ))).2 hz⟩
  · by_cases hσ : z ∈ σ
    · exact h.pins_eq ▸ mem_union_right _ (sub (mem_stabilizer_finset'.1 permutes hσ))
    · rwa [fixes z (mem_sdiff.2 ⟨hz, hσ⟩)]

/-- If the pattern occurs everywhere, then it occurs under every even rearrangement of `σ`. -/
theorem induces_shufflers (h : Trial I parts P O N P') (one : P'.LeavesOne O) (sub : σ ⊆ N) (all : P'.Everywhere parts)
    {Δ : Finset X} (hΔ : Δ ∈ parts) (inside : σ ⊆ Δ) : Induces (shufflers I P P' σ) σ σ := fun c hc => by
  obtain ⟨g, hg, eq⟩ := all Δ hΔ c (hc.mono inside)
  have onσ (z) (hz : z ∈ σ) : g • z = c z := eq z (h.pins_eq ▸ mem_union_right _ (sub hz))
  refine ⟨g, (h.mem_shufflers one sub).2 ⟨h.new.listX.sound g hg, fun z hz => ?_, ?_⟩, onσ⟩
  · rw [eq z (mem_sdiff.1 hz).1, hc.apply_of_notMem (mem_sdiff.1 hz).2]
  · exact mem_stabilizer_finset'.2 fun z hz => onσ z hz ▸ hc.apply_mem hz

/-- The test says that the elements of `Y` that fix `U` also fix `σ`, as in (7.5). -/
theorem reveals_iff (h : Trial I parts P O N P') (one : P'.LeavesOne O) (sub : σ ⊆ N) :
    P'.Reveals U σ ↔ ∀ g ∈ fixing (shufflers I P P' σ) U, ∀ z ∈ σ, g • z = z := by
  have kernel {b} (hb : b ∈ P'.group) := mem_fixing.1 (h.le_shufflers sub hb)
  refine ⟨fun test g hg z hz => ?_, fun trivial r hr fixes permutes ⟨b, hb, eq⟩ z hz => ?_⟩
  · obtain ⟨hg, still⟩ := mem_fixing.1 hg
    obtain ⟨r, hr, b, hb, rfl⟩ := h.new.exists_eq_mul h.new.listX ((h.mem_shufflers one sub).1 hg).1
    obtain ⟨-, fixes, permutes⟩ := (h.mem_shufflers (g := r) one sub).1
      (by simpa using mul_mem hg (inv_mem (kernel hb).1))
    rw [mul_smul, (kernel hb).2 z hz]
    exact test r hr fixes permutes ⟨b, hb, fun p hp => by rw [eq_inv_smul_iff, ← mul_smul, still p hp]⟩ z hz
  · have mem := (h.mem_shufflers one sub).2 ⟨h.new.listX.sound r hr, fixes, permutes⟩
    simpa only [mul_smul, (kernel hb).2 z hz] using trivial (r * b)
      (mem_fixing.2 ⟨mul_mem mem (kernel hb).1, fun p hp => by rw [mul_smul, eq p hp, smul_inv_smul]⟩) z hz

end Trial

end GraphIsomorphism.Deduction
