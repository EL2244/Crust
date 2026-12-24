import RandomWiring.Definitions.Basic
import Shared.Complexity.Circuit.Boolean

/-! # A circuit that is given the codebook makes a chosen-plaintext attack -/

namespace RandomWiring.Sanity
open Complexity

variable {X K : Type} [Bits X] [Bits K] [Finite X]

/-- The gates read at most two plaintexts each, and any one wire reads at most one more. -/
theorem exists_reads_wires [DecidableEq X] {n : ℕ} {wires : Set ((X → X) → F2)}
    (circuit : AddGates (inputs _) n wires) :
    ∃ s : Finset X, s.card ≤ 2 * n ∧ ∀ w ∈ wires, ∃ t : Finset X, t.card ≤ 1 ∧ DependsOn w (s ∪ t : Finset X) := by
  induction circuit with
  | start =>
    refine ⟨∅, by simp, ?_⟩
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨{i.1}, by simp, fun E E' same => congrArg (bit i.2) (same i.1 (by simp))⟩
    · exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  | gate op _ left right ih =>
    obtain ⟨s, few, reads⟩ := ih
    obtain ⟨t₁, one₁, reads₁⟩ := reads _ left
    obtain ⟨t₂, one₂, reads₂⟩ := reads _ right
    refine ⟨s ∪ t₁ ∪ t₂, by grw [Finset.card_union_le, Finset.card_union_le]; omega, ?_⟩
    rintro w (rfl | old)
    · exact ⟨∅, by simp, fun E E' same => congrArg₂ op (reads₁.mono (by grind) same) (reads₂.mono (by grind) same)⟩
    · obtain ⟨t, one, reads⟩ := reads w old
      exact ⟨t, one, reads.mono (by grind)⟩

/-- An attacker of size `Z` sees the ciphertexts of at most `2 Z + n` plaintexts, which it chooses in advance. -/
theorem few_chosen_plaintexts {A : (X → X) → K} {Z : ℕ} (size : HasCirc A Z) :
    ∃ plaintexts : Finset X, plaintexts.card ≤ 2 * Z + len K ∧ ∀ i, DependsOn (fun E => bit i (A E)) plaintexts := by
  classical
  obtain ⟨n, n_le, wires, circuit, outputs⟩ := size
  obtain ⟨s, few, reads⟩ := exists_reads_wires circuit
  choose t one reads using fun i => reads _ (outputs i)
  have := Finset.card_biUnion_le_card_mul Finset.univ t 1 fun i _ => one i
  rw [Finset.card_univ, card_idx] at this
  exact ⟨s ∪ Finset.univ.biUnion t, (Finset.card_union_le _ _).trans (by omega), fun i =>
    (reads i).mono (Finset.union_subset_union_right (Finset.subset_biUnion_of_mem t (Finset.mem_univ i)))⟩

end RandomWiring.Sanity
