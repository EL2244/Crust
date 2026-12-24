import GraphIsomorphism.Deduction.Parts
import GraphIsomorphism.Deduction.Readable

/-!
# Patterns (Section 7.2)

A pattern consists of some pinned points of `Γ` and of the letters of `x` in a window. It is admissible if it says
nothing about the other points of `Γ`. It is stored together with its group and with one occurrence, in each string, for
each possible image of the pins.
-/

noncomputable section

namespace GraphIsomorphism.Deduction

open Complexity Equiv Finset PermGroups Pointwise

/-- What the search stores. -/
structure Pattern (V Ω X : Type) where
  pins : Finset X
  window : Finset Ω
  group : Subgroup (Perm V)
  (inX inY : Finset (Perm V))

variable {V Ω X L : Type}

instance [Coded V] [Fintype V] [DecidableEq V] [Coded Ω] [Coded X] : Coded (Pattern V Ω X) :=
  .comap (fun P => (P.pins, P.window, P.group, P.inX, P.inY)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

/-- The pattern with nothing pinned and nothing read. -/
def Pattern.empty (G : Subgroup (Perm V)) : Pattern V Ω X := ⟨∅, ∅, G, {1}, {1}⟩

variable [MulAction (Perm V) X]

/-- `reps` has an element of `S` for each image of the pins `T`, which lie in a set of `k` points. -/
structure Lists (k : ℕ) (T : Finset X) (S : Set (Perm V)) (reps : Finset (Perm V)) : Prop where
  sound : ∀ r ∈ reps, r ∈ S
  complete : ∀ g ∈ S, ∃ r ∈ reps, ∀ z ∈ T, r • z = g • z
  card_le : #reps ≤ k ^ #T

/-- The points of `N` are pinned too. The elements `reps` of the group take them to all their images. -/
def Pattern.pin [DecidableEq X] [DecidableEq (Perm V)] (P : Pattern V Ω X) (N : Finset X) (reps : Finset (Perm V)) :
    Pattern V Ω X :=
  ⟨P.pins ∪ N, P.window, fixing P.group N, P.inX * reps, P.inY * reps⟩

variable [MulAction (Perm V) Ω] [DecidableEq X] [DecidableEq Ω]

/-- An admissible pair with its group and its lists (Definition 7.5 and Lemma 7.6). -/
structure Admissible (I : Instance V Ω L) (parts : Finset (Finset X)) (P : Pattern V Ω X) : Prop where
  giant : IsGiantOn I.group parts
  pins_subset : P.pins ⊆ ground parts
  window_subset : P.window ⊆ I.window
  readable : Readable (fixing I.group P.pins) I.x P.window
  group_eq : P.group = aut (fixing I.group P.pins) P.window I.x
  alternates : Alternates P.group (free parts P.pins)
  listX : Lists #(ground parts) P.pins (isos I.group P.window I.x I.x) P.inX
  listY : Lists #(ground parts) P.pins (isos I.group P.window I.x I.y) P.inY

/-- The pattern occurs in `x` at the image of its pins under every 3-cycle. The search ends when this fails. -/
def Pattern.Everywhere (P : Pattern V Ω X) (parts : Finset (Finset X)) : Prop :=
  ∀ Δ ∈ parts, ∀ c, IsCycleIn Δ c → ∃ g ∈ P.inX, ∀ z ∈ P.pins, g • z = c z

variable {I : Instance V Ω L} {parts : Finset (Finset X)} {P : Pattern V Ω X} {g r : Perm V} {z : Ω → L}

theorem admissible_empty (giant : IsGiantOn I.group parts) : Admissible I parts (.empty I.group) :=
  have lists (z) : Lists #(ground parts) (∅ : Finset X) (isos I.group ∅ I.x z) ({1} : Finset (Perm V)) :=
    ⟨by simp [isos], by simp, by simp⟩
  { giant
    pins_subset := empty_subset _
    window_subset := empty_subset _
    readable := .empty
    group_eq := Subgroup.ext fun g => by simp [Pattern.empty, Readable.empty.mem_aut, mem_fixing]
    alternates := by
      rw [Pattern.empty, free_empty]
      exact fun Δ hΔ => forall_isCycleIn.2 (giant.threeCycle Δ hΔ)
    listX := lists _
    listY := lists _ }

namespace Admissible

theorem mem_group (h : Admissible I parts P) :
    g ∈ P.group ↔ g ∈ I.group ∧ (∀ z ∈ P.pins, g • z = z) ∧ ∀ p ∈ P.window, I.x (g • p) = I.x p := by
  rw [h.group_eq, h.readable.mem_aut, mem_fixing, and_assoc]

theorem group_le (h : Admissible I parts P) : P.group ≤ I.group := fun _ hg => (h.mem_group.1 hg).1

theorem fixes (h : Admissible I parts P) (hg : g ∈ P.group) : ∀ z ∈ P.pins, g • z = z := (h.mem_group.1 hg).2.1

theorem preserves (h : Admissible I parts P) (hg : g ∈ P.group) : ∀ p ∈ P.window, I.x (g • p) = I.x p :=
  (h.mem_group.1 hg).2.2

theorem invariant_window (h : Admissible I parts P) : Invariant P.group P.window :=
  fun _ hg p => ((h.group_eq.le hg).2.1 p).2

theorem invariant_parts (h : Admissible I parts P) : Invariant P.group parts := h.giant.invariant.mono h.group_le

theorem invariant_free (h : Admissible I parts P) : Invariant P.group (free parts P.pins) :=
  Deduction.invariant_free h.invariant_parts fun _ hg z hz => by rwa [h.fixes hg z hz]

theorem separate (h : Admissible I parts P) : Separate (free parts P.pins) := h.giant.separate.free

theorem mul_mem_isos (h : Admissible I parts P) (hr : r ∈ isos I.group P.window I.x z) (hg : g ∈ P.group) :
    r * g ∈ isos I.group P.window I.x z :=
  ⟨I.group.mul_mem hr.1 (h.group_le hg), fun p hp => by
    rw [mul_smul, hr.2 _ (h.invariant_window g hg p hp), h.preserves hg p hp]⟩

/-- **Lemma 7.6.** The occurrences are the cosets of the group that the list represents. -/
theorem exists_eq_mul (h : Admissible I parts P) {k reps} (list : Lists k P.pins (isos I.group P.window I.x z) reps)
    (hg : g ∈ isos I.group P.window I.x z) : ∃ r ∈ reps, ∃ b ∈ P.group, g = r * b := by
  obtain ⟨r, hr, same⟩ := list.complete g hg
  refine ⟨r, hr, r⁻¹ * g, h.group_eq.ge (h.readable.inv_mul_mem ?_ (list.sound r hr).2 hg.2), by simp⟩
  exact mem_fixing.2 ⟨I.group.mul_mem (I.group.inv_mem (list.sound r hr).1) hg.1, fun z hz => by
    rw [mul_smul, ← same z hz, inv_smul_smul]⟩

/-- Step (a) of Definition 7.5. -/
theorem pin [DecidableEq (Perm V)] (h : Admissible I parts P) {N : Finset X} (new : N ⊆ ground parts \ P.pins)
    {reps : Finset (Perm V)} (images : Lists #(ground parts) N P.group reps) : Admissible I parts (P.pin N reps) := by
  have readable := h.readable.mono (fixing_mono le_rfl (subset_union_left (s₂ := N)))
  have lists {z old} (list : Lists #(ground parts) P.pins (isos I.group P.window I.x z) old) :
      Lists #(ground parts) (P.pins ∪ N) (isos I.group P.window I.x z) (old * reps) := by
    refine ⟨forall_mem_image₂.2 fun r hr s hs => ?_, fun g hg => ?_, card_mul_le.trans ?_⟩
    · exact h.mul_mem_isos (list.sound r hr) (images.sound s hs)
    · obtain ⟨r, hr, b, hb, rfl⟩ := h.exists_eq_mul list hg
      obtain ⟨s, hs, same⟩ := images.complete b hb
      refine ⟨r * s, mul_mem_mul hr hs, forall_mem_union.2 ⟨fun z hz => ?_, fun z hz => ?_⟩⟩
      · rw [mul_smul, mul_smul, h.fixes hb z hz, h.fixes (images.sound s hs) z hz]
      · rw [mul_smul, mul_smul, same z hz]
    · rw [card_union_of_disjoint (subset_sdiff.1 new).2.symm, pow_add]
      exact Nat.mul_le_mul list.card_le images.card_le
  refine ⟨h.giant, union_subset h.pins_subset (subset_sdiff.1 new).1, h.window_subset, readable,
    Subgroup.ext fun g => ?_, forall_mem_free.2 fun Δ hΔ c hc => ?_, lists h.listX, lists h.listY⟩
  · simp only [Pattern.pin, readable.mem_aut, mem_fixing, h.mem_group, forall_mem_union]
    tauto
  · obtain ⟨g, hg, eq⟩ := h.alternates _ (sdiff_mem_free hΔ) c
      (hc.mono (sdiff_subset_sdiff Subset.rfl subset_union_left))
    rw [ground_free] at eq ⊢
    exact ⟨g, mem_fixing.2 ⟨hg, fun z hz => (eq z (new hz)).trans (hc.apply_of_notMem (by simp [Pattern.pin, hz]))⟩,
      fun z hz => eq z (sdiff_subset_sdiff Subset.rfl subset_union_left hz)⟩

end Admissible

end GraphIsomorphism.Deduction
