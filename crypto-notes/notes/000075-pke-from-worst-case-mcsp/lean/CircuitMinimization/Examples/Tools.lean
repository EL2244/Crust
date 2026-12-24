import Mathlib
import Shared.Complexity.Circuit.Boolean
import Shared.Probability.Uniform

/-! # Two facts that the tests use -/

namespace CircuitMinimization.Examples
open Complexity Finset

/-- A bit is fair if some translation of the coins flips it. -/
theorem fair_of_flips {Ω : Type} [AddGroup Ω] [Finite Ω] {E : Ω → Prop} (δ : Ω) (flips : ∀ ω, E (ω + δ) ↔ ¬E ω) :
    (unif Ω).pr E = 1 / 2 := by
  have same := pr_unif_comp (law_add_right δ) E
  simp only [flips, Law.pr_not] at same
  linarith

variable {ι : Type} [Finite ι] {t : ℕ}

/-- Each wire of a circuit depends on the 2t inputs that the gates read, and on at most one more. -/
theorem wires_read_few_bits [DecidableEq ι] {S : Set ((ι → F2) → F2)} (h : AddGates (inputs (ι → F2)) t S) :
    ∃ R : Finset ι, #R ≤ 2 * t ∧ ∀ w ∈ S, ∃ R' : Finset ι, #R' ≤ 1 ∧ DependsOn w ↑(R ∪ R') := by
  induction h with
  | start =>
    refine ⟨∅, le_rfl, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨{i.1}, by simp, fun _ _ same => same i.1 (by simp)⟩, ⟨∅, by simp, fun _ _ _ => rfl⟩]
  | gate op _ ha hb ih =>
    obtain ⟨R, few, reads⟩ := ih
    obtain ⟨A, oneA, readsA⟩ := reads _ ha
    obtain ⟨B, oneB, readsB⟩ := reads _ hb
    refine ⟨R ∪ A ∪ B, by have := card_union_le (R ∪ A) B; have := card_union_le R A; omega, ?_⟩
    rintro w (rfl | hw)
    · exact ⟨∅, by simp, fun x x' same => congrArg₂ op (readsA.mono (by grind) same) (readsB.mono (by grind) same)⟩
    · obtain ⟨R', one, h⟩ := reads w hw
      exact ⟨R', one, h.mono (by grind)⟩

/-- A circuit with t gates reads at most 2t + 1 bits. -/
theorem reads_few_bits {D : (ι → F2) → F2} (small : HasCirc D t) : ∃ J : Finset ι, #J ≤ 2 * t + 1 ∧ DependsOn D J := by
  classical
  obtain ⟨n, le, S, gates, output⟩ := hasCirc_F2.1 small
  obtain ⟨R, few, reads⟩ := wires_read_few_bits gates
  obtain ⟨R', one, reads⟩ := reads D output
  exact ⟨R ∪ R', (card_union_le ..).trans (by omega), reads⟩

end CircuitMinimization.Examples
