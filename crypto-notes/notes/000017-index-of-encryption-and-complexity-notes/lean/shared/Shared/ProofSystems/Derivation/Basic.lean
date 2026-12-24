import Shared.ProofSystems.Derivation
/-!
# Working with derivations

Facts that hold in every proof system: induction over the lines, concatenation, and simulation of one system by another.
-/
namespace ProofSystems
variable {Line Line' : Type} {R R' : List Line → Line → Prop} {S : List Line' → Line' → Prop} {lines lines' : List Line}

namespace Derivation

/-- A property that every inference preserves holds for all lines. -/
theorem forall_mem (h : Derivation R lines) {P : Line → Prop}
    (step : ∀ ps l, R ps l → (∀ p ∈ ps, P p) → P l) : ∀ l ∈ lines, P l := by
  induction h with
  | nil => simp
  | cons _ hr hs ih => exact List.forall_mem_cons.2 ⟨step _ _ hr fun p hp => ih p (hs hp), ih⟩

/-- It is enough that the inferences among the lines preserve the property. -/
theorem forall_mem_within (h : Derivation R lines) {P : Line → Prop}
    (step : ∀ ps l, R ps l → l ∈ lines → ps ⊆ lines → (∀ p ∈ ps, P p) → P l) : ∀ l ∈ lines, P l := by
  induction h with
  | nil => simp
  | cons _ hr hs ih =>
    have ih := ih fun ps l hr hl hs => step ps l hr (.tail _ hl) (List.subset_cons_of_subset _ hs)
    exact List.forall_mem_cons.2 ⟨step _ _ hr (.head _) (List.subset_cons_of_subset _ hs) fun p hp => ih p (hs hp), ih⟩

theorem exists_premises (h : Derivation R lines) : ∀ l ∈ lines, ∃ ps, R ps l ∧ ps ⊆ lines :=
  h.forall_mem_within fun ps _ hr _ hs _ => ⟨ps, hr, hs⟩

/-- A translation of lines that respects inferences translates derivations. -/
theorem map (h : Derivation R lines) (f : Line → Line') (hf : ∀ ps l, R ps l → ∃ qs, S qs (f l) ∧ qs ⊆ ps.map f) :
    Derivation S (lines.map f) := by
  induction h with
  | nil => exact nil
  | cons _ hr hs ih =>
    obtain ⟨qs, hq, hsub⟩ := hf _ _ hr
    exact ih.cons hq (hsub.trans (List.map_subset f hs))

theorem mono (h : Derivation R lines) (hR : ∀ ps l, R ps l → R' ps l) : Derivation R' lines := by
  simpa using h.map id fun ps l hr => ⟨ps, hR ps l hr, by simp⟩

theorem append (h : Derivation R lines) (h' : Derivation R lines') : Derivation R (lines ++ lines') := by
  induction h with
  | nil => exact h'
  | cons _ hr hs ih => exact ih.cons hr (List.subset_append_of_subset_left _ hs)

/-- If each inference can be imitated in at most `c` lines, then a derivation can be imitated in `c` times as many. -/
theorem simulate (h : Derivation R lines) (f : Line → Line') (c : Nat)
    (step : ∀ ps l, R ps l → ∀ old, Derivation S old → (∀ p ∈ ps, f p ∈ old) →
      ∃ new, Derivation S new ∧ old ⊆ new ∧ f l ∈ new ∧ new.length ≤ old.length + c) :
    ∃ new, Derivation S new ∧ (∀ l ∈ lines, f l ∈ new) ∧ new.length ≤ c * lines.length := by
  induction h with
  | nil => exact ⟨[], nil, by simp, by simp⟩
  | cons _ hr hs ih =>
    obtain ⟨old, hold, hmem, hlen⟩ := ih
    obtain ⟨new, hnew, hsub, hl, hlen'⟩ := step _ _ hr old hold fun p hp => hmem p (hs hp)
    refine ⟨new, hnew, List.forall_mem_cons.2 ⟨hl, fun l h => hsub (hmem l h)⟩, ?_⟩
    rw [List.length_cons, Nat.mul_succ]; omega

/-- The lines numbered from the oldest: each is inferred from lines with smaller numbers. -/
theorem exists_numbering [Inhabited Line] (h : Derivation R lines) :
    ∃ line : Nat → Line, (∀ l, l ∈ lines ↔ ∃ i < lines.length, line i = l) ∧
      ∀ i < lines.length, ∃ ps, R ps (line i) ∧ ∀ p ∈ ps, ∃ j < i, line j = p := by
  induction h with
  | nil => exact ⟨default, by simp, by simp⟩
  | @cons old ps l _ hr hs ih =>
    obtain ⟨line, hmem, hstep⟩ := ih
    refine ⟨fun i => if i < old.length then line i else l, fun a => ?_, fun i hi => ?_⟩
    · rw [List.mem_cons, hmem]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨old.length, by simp, by simp⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, ite_eq_left hi⟩
      · rintro ⟨i, -, rfl⟩
        by_cases hi : i < old.length
        · exact .inr ⟨i, hi, (ite_eq_left hi).symm⟩
        · exact .inl (ite_eq_right hi)
    · by_cases hi' : i < old.length
      · obtain ⟨qs, hq, hqs⟩ := hstep i hi'
        refine ⟨qs, by simpa [hi'] using hq, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := hqs p hp
        exact ⟨j, hj, ite_eq_left (by omega)⟩
      · refine ⟨ps, by simpa [hi'] using hr, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := (hmem p).1 (hs hp)
        exact ⟨j, by omega, ite_eq_left hj⟩

/-- The height of a derivation is at most its length. -/
theorem heightAtMost_length (h : Derivation R lines) : HeightAtMost R lines lines.length := by
  classical
  induction h with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | @cons old ps l _ hr hs ih =>
    obtain ⟨level, ih⟩ := ih
    refine ⟨fun a => if a ∈ old then level a else old.length + 1, fun a ha => ?_⟩
    by_cases hold : a ∈ old
    · obtain ⟨hle, qs, hq, hqs⟩ := ih a hold
      refine ⟨by simp [hold]; omega, qs, hq, fun p hp => ?_⟩
      simp [hold, hqs p hp]
    · obtain rfl : a = l := by simpa [hold] using ha
      refine ⟨by simp [hold], ps, hr, fun p hp => ?_⟩
      simpa [hold, hs hp, Nat.lt_succ_iff] using (ih p (hs hp)).1

end Derivation

theorem HeightAtMost.mono {h h' : Nat} (H : HeightAtMost R lines h) (hle : h ≤ h') : HeightAtMost R lines h' :=
  H.imp fun _ H l hl => ⟨Nat.le_trans (H l hl).1 hle, (H l hl).2⟩

/-- The line has a derivation, of any size. -/
def Derivable (R : List Line → Line → Prop) (l : Line) : Prop := ∃ lines, Derivation R lines ∧ l ∈ lines

theorem Derivable.together {ps : List Line} (h : ∀ p ∈ ps, Derivable R p) : ∃ lines, Derivation R lines ∧ ps ⊆ lines := by
  induction ps with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons p ps ih =>
    obtain ⟨⟨a, ha, hp⟩, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨b, hb, hps⟩ := ih h
    exact ⟨a ++ b, ha.append hb, List.cons_subset.2 ⟨by simp [hp], List.subset_append_of_subset_right _ hps⟩⟩

theorem Derivable.infer {ps : List Line} {l : Line} (hr : R ps l) (h : ∀ p ∈ ps, Derivable R p) : Derivable R l :=
  let ⟨lines, hd, hs⟩ := Derivable.together h
  ⟨l :: lines, hd.cons hr hs, .head _⟩

theorem Derivable.induct {P : Line → Prop} {l : Line} (h : Derivable R l)
    (step : ∀ ps l, R ps l → (∀ p ∈ ps, P p) → P l) : P l :=
  let ⟨_, hd, hl⟩ := h
  hd.forall_mem step l hl

end ProofSystems
