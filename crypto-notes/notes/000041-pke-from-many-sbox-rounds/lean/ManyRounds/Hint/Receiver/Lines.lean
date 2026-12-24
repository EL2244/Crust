import ManyRounds.Cipher.Invertible
import ManyRounds.Hint.Questions
import ManyRounds.Hint.SpecialColumns

/-! # Equal answers mean equal lines -/

noncomputable section
namespace ManyRounds.Receiver
open Pke Finset Function Classical

variable {D u R j : ℕ} {C : Design D u} {L : Lists C R} {key : C.Key R} {τ : Test D (seedLength R D u)}
  {β : Cell D} {σ : Word C.K} {b b' : State D C.K}

/-! ## The inputs that are asked about -/

theorem kept_asked (h : σ ∈ L.kept j) : σ ∈ L.asked j := by
  simp only [Lists.asked, mem_union]
  exact .inl (.inl (.inl h))

theorem probes_asked {a : Word C.K × Word C.K} (h : a ∈ L.probes j) : a.1 ∈ L.asked j ∧ a.2 ∈ L.asked j := by
  simp only [Lists.asked, mem_union, mem_image]
  exact ⟨.inl (.inl (.inr ⟨a, h, rfl⟩)), .inl (.inr ⟨a, h, rfl⟩)⟩

theorem references_asked {i : Fin (seedLength R D u)} (h : σ ∈ L.references i) : σ ∈ L.asked j := by
  simp only [Lists.asked, mem_union, mem_biUnion]
  exact .inr ⟨i, mem_univ i, h⟩

theorem zero_asked : 0 ∈ L.asked j := references_asked (L.zero_mem_references 0)

theorem asks_single (column : C.column j β = τ.column) (free : τ.shiftCell C j ≠ β) (asked : σ ∈ L.asked j)
    (allowed : ∀ s, Special (β s) → σ s = 0) : L.Asks j τ (Pi.single β σ) := by
  refine ⟨fun γ s special => ?_, Pi.single_eq_of_ne free _, β, column, σ, asked, false, ?_⟩
  · by_cases h : γ = β
    · subst h
      rw [Pi.single_eq_same]
      exact allowed s special
    · rw [Pi.single_eq_of_ne h]
      rfl
  · rw [ite_eq_right Bool.false_ne_true, Pi.single_zero]
    rfl

variable (large : Large R D u)

include large in
theorem shiftCell_ne_spare (τ : Test D (seedLength R D u)) {k : Fin 4} (h : k < 2) :
    τ.shiftCell C j ≠ C.spare j τ.column k := fun same => by
  have := large.spare_injective j τ.column same
  split at this <;> omega

include large in
theorem asks_spare (τ : Test D (seedLength R D u)) (k : Fin 4) (asked : σ ∈ L.asked j) (h : k < 2 := by decide) :
    L.Asks j τ (Pi.single (C.spare j τ.column k) σ) :=
  asks_single (large.column_spare ..) (shiftCell_ne_spare large τ h) asked
    fun s special => absurd special (large.unrestricted_spare j τ.column k s)

include large in
theorem asks_shifted (τ : Test D (seedLength R D u)) (asked : σ ∈ L.asked j) :
    L.Asks j τ (Pi.single (C.spare j τ.column 0) σ + Pi.single (C.spare j τ.column 1) 1) := by
  refine ⟨(Allowed.single (large.unrestricted_spare j _ 0) σ).add (Allowed.single (large.unrestricted_spare j _ 1) 1), ?_,
    C.spare j τ.column 0, large.column_spare .., σ, asked, true, funext fun γ => ?_⟩
  · rw [Pi.add_apply, Pi.single_eq_of_ne (shiftCell_ne_spare large τ (k := 0) (by decide)),
      Pi.single_eq_of_ne (shiftCell_ne_spare large τ (k := 1) (by decide)), add_zero]
  · rw [ite_eq_left rfl, Pi.add_apply]
    by_cases h : γ = C.spare j τ.column 0
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_of_ne ((large.spare_injective j τ.column).ne (by decide)), update_self, add_zero]
    · rw [Pi.single_eq_of_ne h, update_of_ne h, zero_add]

/-! ## The lines that they select -/

/-- The weight of the cell β in the sum that selects the line. -/
def weight (C : Design D u) (j : ℕ) (τ : Test D (seedLength R D u)) (β : Cell D) : C.K :=
  C.matrix j τ.column τ.half τ.partner (β 0)

theorem weight_ne_zero : weight C j τ β ≠ 0 := (C.suitable j _ _).entry_ne_zero _ _

theorem line_single (τ : Test D (seedLength R D u)) (column : C.column j β = τ.column) (σ : Word C.K) :
    τ.line key j (Pi.single β σ) = weight C j τ β * (key.layer j β).1 σ τ.half := by
  rw [Test.line, C.round_single, Test.target, Cell.fedBy_self, Cell.fedBy_other, ite_eq_left column, weight]

include large in
theorem line_shifted (τ : Test D (seedLength R D u)) (σ : Word C.K) :
    τ.line key j (Pi.single (C.spare j τ.column 0) σ + Pi.single (C.spare j τ.column 1) 1) =
      τ.line key j (Pi.single (C.spare j τ.column 0) σ) + τ.line key j (Pi.single (C.spare j τ.column 1) 1) := by
  refine congrFun (congrFun (C.round_add fun γ => ?_) τ.target) τ.half
  by_cases h : γ = C.spare j τ.column 0
  · subst h
    exact .inr (Pi.single_eq_of_ne ((large.spare_injective j τ.column).ne (by decide)) _)
  · exact .inl (Pi.single_eq_of_ne h _)

variable (stage : j < R) (fingerprints : Fingerprints L.references key)
include stage fingerprints

theorem line_onto (τ : Test D (seedLength R D u)) (column : C.column j β = τ.column) :
    Surjective fun a : L.asked j => τ.line key j (Pi.single β a.1) := fun v => by
  obtain ⟨i, a, listed, value⟩ := fingerprints.onto j stage β τ.half ((weight C j τ β)⁻¹ * v)
  exact ⟨⟨a, references_asked listed⟩, (line_single τ column a).trans (by rw [value, mul_inv_cancel_left₀ weight_ne_zero])⟩

include large in
/-- Two inputs select the same line exactly if they get the same answers for all lists. -/
theorem same_answers_iff (asks : L.Asks j τ b) (asks' : L.Asks j τ b') :
    (∀ i, (⟨{ τ with list := i }, b, asks⟩ : L.Question j).Positive key ↔
      (⟨{ τ with list := i }, b', asks'⟩ : L.Question j).Positive key) ↔ τ.line key j b = τ.line key j b' := by
  show (∀ i, (∃ a ∈ L.references i, τ.line key j (Pi.single (C.spare j τ.column 0) a) = τ.line key j b) ↔
    ∃ a ∈ L.references i, τ.line key j (Pi.single (C.spare j τ.column 0) a) = τ.line key j b') ↔ _
  refine ⟨fun same => ?_, fun same i => by rw [same]⟩
  have nonzero : weight C j τ (C.spare j τ.column 0) ≠ 0 := weight_ne_zero
  refine (div_left_inj' nonzero).1 (fingerprints.injective j stage τ.column τ.half (funext fun i => propext ?_))
  simpa only [line_single τ (large.column_spare j τ.column 0), eq_div_iff nonzero, mul_comm (weight C j τ _)] using same i

end ManyRounds.Receiver
