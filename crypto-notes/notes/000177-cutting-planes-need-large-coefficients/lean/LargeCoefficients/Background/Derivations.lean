import Mathlib
import Shared.ProofSystems.Derivation.Cost
/-! # Three facts about derivations in any system -/
namespace LargeCoefficients
open ProofSystems
variable {Line : Type} {R : List Line → Line → Prop} {lines : List Line}

/-- A family of lines, each derived from those of lower rank, has a derivation at the sum of the costs. -/
theorem exists_derivation_of_rank {α : Type} [Fintype α] (rank cost : α → ℕ) (line : α → Line)
    (step : ∀ a given, (∀ a', rank a' < rank a → line a' ∈ given) → DerivableAtCost R (fun _ => 1) given (line a) (cost a)) :
    ∃ lines, Derivation R lines ∧ (∀ a, line a ∈ lines) ∧ lines.length ≤ ∑ a, cost a := by
  classical
  suffices ∀ S : Finset α, (∀ a ∈ S, ∀ a', rank a' < rank a → a' ∈ S) →
      ∃ lines, Derivation R lines ∧ (∀ a ∈ S, line a ∈ lines) ∧ lines.length ≤ ∑ a ∈ S, cost a by
    simpa using this .univ
  intro S
  induction S using Finset.induction_on_max_value rank with
  | empty => exact fun _ => ⟨[], .nil, by simp, by simp⟩
  | insert a S new highest ih =>
    intro closed
    obtain ⟨old, valid, has, length⟩ := ih (by grind)
    obtain ⟨lines, valid, sub, mem, length'⟩ := step a old (by grind) old valid (List.Subset.refl _)
    rw [sum_map_one, sum_map_one] at length'
    exact ⟨lines, valid, by grind, by rw [Finset.sum_insert new]; omega⟩

/-- The system `R`, restricted to lines with the property `P`. -/
def Restricted (R : List Line → Line → Prop) (P : Line → Prop) (premises : List Line) (line : Line) : Prop :=
  R premises line ∧ P line

theorem of_restricted {P : Line → Prop} (h : Derivation (Restricted R P) lines) : Derivation R lines ∧ ∀ l ∈ lines, P l :=
  ⟨h.mono fun _ _ h => h.1, h.forall_mem fun _ _ h _ => h.2⟩

/-- No line has to be derived twice. -/
theorem exists_nodup (h : Derivation R lines) : ∃ once, Derivation R once ∧ once.Nodup ∧ ∀ l, l ∈ once ↔ l ∈ lines := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @cons _ _ line _ rule premises ih =>
    obtain ⟨once, valid, nodup, same⟩ := ih
    by_cases old : line ∈ once
    · exact ⟨once, valid, nodup, by grind⟩
    · exact ⟨line :: once, valid.cons rule fun l h => (same l).2 (premises h), List.nodup_cons.2 ⟨old, nodup⟩,
        by simp [same]⟩

end LargeCoefficients
