import Shared.Quantum.Permutation.Compression

/-! # Adding and removing the entry at a query point -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset
variable {Φ Z A E : Type} {O : IdealOracle Φ Z A E} {φ : Φ} {z : Z} {a b : A} {e : E} {I J : Finset E}

/-! ## Databases -/

theorem Contains.mono (h : O.Contains φ I) (hJ : J ⊆ I) : O.Contains φ J := fun e he => h e (hJ he)

theorem Contains.answer_eq (h : O.Contains φ I) (ha : O.entry z a ∈ I) : O.answer φ z = a := (O.has_entry _ _ _).1 (h _ ha)

@[simp] theorem contains_empty : O.Contains φ ∅ := by simp [Contains]

theorem contains_insert [DecidableEq E] : O.Contains φ (insert e I) ↔ O.Has φ e ∧ O.Contains φ I := by simp [Contains]

theorem IsDatabase.mono (h : O.IsDatabase I) (hJ : J ⊆ I) : O.IsDatabase J := h.elim fun φ h => ⟨φ, h.mono hJ⟩

@[simp] theorem isDatabase_empty [Nonempty Φ] : O.IsDatabase ∅ := ⟨Classical.arbitrary Φ, contains_empty⟩

theorem IsDatabase.answer_unique (h : O.IsDatabase I) (ha : O.entry z a ∈ I) (hb : O.entry z b ∈ I) : a = b :=
  h.elim fun _ h => (h.answer_eq ha).symm.trans (h.answer_eq hb)

/-- `I` holds an answer for `z`. -/
def Defined (O : IdealOracle Φ Z A E) (z : Z) (I : Finset E) : Prop := ∃ a, O.entry z a ∈ I

theorem Defined.mono (h : O.Defined z J) (hJ : J ⊆ I) : O.Defined z I := h.elim fun a h => ⟨a, hJ h⟩

theorem defined_insert [DecidableEq E] : O.Defined z (insert (O.entry z a) J) := ⟨a, mem_insert_self _ _⟩

theorem card_insert_entry [DecidableEq E] (hJ : ¬O.Defined z J) : #(insert (O.entry z a) J) = #J + 1 :=
  card_insert_of_notMem fun h => hJ ⟨a, h⟩

theorem insert_entry_injective [DecidableEq E] (hJ : ¬O.Defined z J) : (fun a => insert (O.entry z a) J).Injective := by
  intro a b h
  have : O.entry z a ∈ insert (O.entry z b) J := (congrArg (O.entry z a ∈ ·) h).mp (mem_insert_self _ _)
  exact O.entry_injective z ((mem_insert.1 this).resolve_right fun h => hJ ⟨a, h⟩)

/-! ## Looking up an answer -/

theorem lookup_eq_none : O.lookup z I = none ↔ ¬O.Defined z I := by
  unfold lookup Defined
  split_ifs with h <;> simp [h]

theorem entry_mem_of_lookup (h : O.lookup z I = some a) : O.entry z a ∈ I := by
  unfold lookup at h
  by_cases hz : ∃ a, O.entry z a ∈ I
  · rw [dite_eq_left hz] at h
    exact Option.some.inj h ▸ hz.choose_spec
  · rw [dite_eq_right hz] at h
    cases h

theorem IsDatabase.lookup_eq_some (hI : O.IsDatabase I) : O.lookup z I = some a ↔ O.entry z a ∈ I := by
  refine ⟨entry_mem_of_lookup, fun ha => ?_⟩
  cases h : O.lookup z I with
  | none => exact (lookup_eq_none.1 h ⟨a, ha⟩).elim
  | some b => rw [hI.answer_unique ha (entry_mem_of_lookup h)]

/-! ## Forgetting an entry -/

theorem IsDatabase.mem_forget (hI : O.IsDatabase I) : e ∈ O.forget z I ↔ e ∈ I ∧ ∀ a, e ≠ O.entry z a := by
  simp [forget, hI]

theorem forget_of_not_isDatabase (hI : ¬O.IsDatabase I) : O.forget z I = I := by simp [forget, hI]

theorem forget_subset (O : IdealOracle Φ Z A E) (z : Z) (I : Finset E) : O.forget z I ⊆ I := fun e he => by
  by_cases hI : O.IsDatabase I
  · exact (hI.mem_forget.1 he).1
  · rwa [forget_of_not_isDatabase hI] at he

@[simp] theorem isDatabase_forget : O.IsDatabase (O.forget z I) ↔ O.IsDatabase I :=
  ⟨fun h => by_contra fun hI => hI (by rwa [forget_of_not_isDatabase hI] at h), fun h => h.mono (O.forget_subset z I)⟩

theorem forget_of_not_defined (hz : ¬O.Defined z I) : O.forget z I = I := by
  by_cases hI : O.IsDatabase I
  · exact Subset.antisymm (O.forget_subset z I) fun e he => hI.mem_forget.2 ⟨he, fun a h => hz ⟨a, h ▸ he⟩⟩
  · exact forget_of_not_isDatabase hI

theorem IsDatabase.not_defined_forget (hI : O.IsDatabase I) : ¬O.Defined z (O.forget z I) :=
  fun ⟨a, ha⟩ => (hI.mem_forget.1 ha).2 a rfl

theorem forget_forget (O : IdealOracle Φ Z A E) (z : Z) (I : Finset E) : O.forget z (O.forget z I) = O.forget z I := by
  by_cases hI : O.IsDatabase I
  · exact forget_of_not_defined hI.not_defined_forget
  · rw [forget_of_not_isDatabase hI, forget_of_not_isDatabase hI]

theorem forget_ne_iff : O.forget z I ≠ I ↔ O.IsDatabase I ∧ O.Defined z I :=
  ⟨fun h => ⟨by_contra fun hI => h (forget_of_not_isDatabase hI), by_contra fun hz => h (forget_of_not_defined hz)⟩,
    fun h e => h.1.not_defined_forget (z := z) (by rw [e]; exact h.2)⟩

variable [DecidableEq E]

theorem IsDatabase.forget_eq_erase (hI : O.IsDatabase I) (ha : O.entry z a ∈ I) : O.forget z I = I.erase (O.entry z a) := by
  ext e
  rw [hI.mem_forget, mem_erase]
  refine ⟨fun h => ⟨h.2 a, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
  rintro b rfl
  exact h.1 (by rw [hI.answer_unique ha h.2])

theorem IsDatabase.insert_forget (hI : O.IsDatabase I) (ha : O.entry z a ∈ I) : insert (O.entry z a) (O.forget z I) = I := by
  rw [hI.forget_eq_erase ha, insert_erase ha]

theorem IsDatabase.forget_insert (hI : O.IsDatabase (insert (O.entry z a) J)) (hJ : ¬O.Defined z J) :
    O.forget z (insert (O.entry z a) J) = J := by
  rw [hI.forget_eq_erase (mem_insert_self _ _), erase_insert fun h => hJ ⟨a, h⟩]

theorem IsDatabase.card_forget (hI : O.IsDatabase I) (hz : O.Defined z I) : #(O.forget z I) + 1 = #I := by
  obtain ⟨a, ha⟩ := hz
  rw [← card_insert_entry (a := a) hI.not_defined_forget, hI.insert_forget ha]

/-! ## The possible answers -/

variable [Fintype A]

open Classical in
/-- The answers at `z` that are consistent with `J`. -/
def answers (O : IdealOracle Φ Z A E) (z : Z) (J : Finset E) : Finset A := {a | O.IsDatabase (insert (O.entry z a) J)}

theorem mem_answers : a ∈ O.answers z J ↔ O.IsDatabase (insert (O.entry z a) J) := by simp [answers]

theorem mem_answers_iff_exists : a ∈ O.answers z J ↔ ∃ φ, O.answer φ z = a ∧ O.Contains φ J := by
  simp only [mem_answers, IsDatabase, contains_insert, O.has_entry]

theorem IsDatabase.answers_nonempty (hJ : O.IsDatabase J) (z : Z) : (O.answers z J).Nonempty :=
  hJ.elim fun φ h => ⟨_, mem_answers_iff_exists.2 ⟨φ, rfl, h⟩⟩

theorem answers_subset (hJ : J ⊆ I) : O.answers z I ⊆ O.answers z J := fun _ ha =>
  mem_answers.2 ((mem_answers.1 ha).mono (insert_subset_insert _ hJ))

/-- A new query has at least `n` possible answers as long as the database has at most `t` entries. -/
def ManyAnswers (O : IdealOracle Φ Z A E) (t : ℕ) (n : ℝ) : Prop :=
  ∀ z J, O.IsDatabase J → ¬O.Defined z J → #J ≤ t → n ≤ #(O.answers z J)

variable [Fintype E]

theorem extensions_forget (hJ : ¬O.Defined z J) :
    extensions (O.forget z) J = (O.answers z J).image fun a => insert (O.entry z a) J := by
  ext I
  simp only [mem_extensions, mem_image, mem_answers]
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨hI, a, ha⟩ := forget_ne_iff.1 h.symm
    exact ⟨a, by rwa [hI.insert_forget ha], hI.insert_forget ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha.forget_insert hJ, fun h => hJ (by rw [← h]; exact defined_insert)⟩

theorem insert_mem_extensions (hJ : ¬O.Defined z J) (ha : a ∈ O.answers z J) :
    insert (O.entry z a) J ∈ extensions (O.forget z) J := by
  rw [extensions_forget hJ]; exact mem_image.2 ⟨a, ha, rfl⟩

theorem extensions_forget_nonempty : (extensions (O.forget z) J).Nonempty ↔ O.IsDatabase J ∧ ¬O.Defined z J := by
  constructor
  · rintro ⟨I, hI⟩
    obtain ⟨rfl, h⟩ := mem_extensions.1 hI
    have hI := (forget_ne_iff.1 h.symm).1
    exact ⟨isDatabase_forget.2 hI, hI.not_defined_forget⟩
  · exact fun h => (h.1.answers_nonempty z).elim fun _ ha => ⟨_, insert_mem_extensions h.2 ha⟩

theorem card_extensions_forget (hJ : ¬O.Defined z J) : #(extensions (O.forget z) J) = #(O.answers z J) := by
  rw [extensions_forget hJ, card_image_of_injective _ (insert_entry_injective hJ)]

theorem extensionAmp_forget (hJ : ¬O.Defined z J) : extensionAmp (O.forget z) J = (√(#(O.answers z J) : ℝ))⁻¹ := by
  rw [extensionAmp, card_extensions_forget hJ]

theorem sum_extensions_forget {M : Type} [AddCommMonoid M] (hJ : ¬O.Defined z J) (g : Finset E → M) :
    ∑ I ∈ extensions (O.forget z) J, g I = ∑ a ∈ O.answers z J, g (insert (O.entry z a) J) := by
  rw [extensions_forget hJ, sum_image fun _ _ _ _ h => insert_entry_injective hJ h]

theorem validAlong_forget {h : Ket (Finset E)} :
    ValidAlong (O.forget z) h ↔ ∀ J, ¬O.Defined z J → ∑ a ∈ O.answers z J, h (insert (O.entry z a) J) = 0 := by
  refine ⟨fun hh J hJ => (sum_extensions_forget hJ h).symm.trans (hh J), fun hh J => ?_⟩
  by_cases hJ : O.Defined z J
  · exact sum_eq_zero fun I hI => ((extensions_forget_nonempty.1 ⟨I, hI⟩).2 hJ).elim
  · rw [sum_extensions_forget hJ, hh J hJ]

/-! ## Compression at a query point -/

theorem compress_mulVec_of_not_isDatabase (h : Ket (Finset E)) (hI : ¬O.IsDatabase I) : (O.compress z *ᵥ h) I = h I :=
  compressAlong_mulVec_inert (O.forget_forget z) h fun hJ => hI (isDatabase_forget.1 (extensions_forget_nonempty.1 hJ).1)

/-- After a valid vector is decompressed at `z`, every database is defined there. -/
theorem compress_mulVec_of_not_defined {h : Ket (Finset E)} (hh : ValidAlong (O.forget z) h) (hJ : O.IsDatabase J)
    (hz : ¬O.Defined z J) : (O.compress z *ᵥ h) J = 0 :=
  hh.compress_base (O.forget_forget z) (extensions_forget_nonempty.2 ⟨hJ, hz⟩)

theorem compress_mulVec_insert {h : Ket (Finset E)} (hh : ValidAlong (O.forget z) h) (hJ : ¬O.Defined z J)
    (ha : a ∈ O.answers z J) : (O.compress z *ᵥ h) (insert (O.entry z a) J) =
      h (insert (O.entry z a) J) + ((√(#(O.answers z J) : ℝ))⁻¹ : ℝ) * h J := by
  rw [← extensionAmp_forget hJ]
  exact hh.compress_extension (O.forget_forget z) (insert_mem_extensions hJ ha)

omit [Fintype A]
variable (O) (z)

@[simp] theorem conjTranspose_compress : (O.compress z)ᴴ = O.compress z := conjTranspose_compressAlong _

theorem compress_mul_self : O.compress z * O.compress z = 1 := compressAlong_mul_self (O.forget_forget z)

theorem compress_compress (h : Ket (Finset E)) : O.compress z *ᵥ O.compress z *ᵥ h = h :=
  compressAlong_compressAlong (O.forget_forget z) h

theorem isUnitary_compress : IsUnitary (O.compress z) := isUnitary_compressAlong (O.forget_forget z)

end Shared.Quantum.IdealOracle
