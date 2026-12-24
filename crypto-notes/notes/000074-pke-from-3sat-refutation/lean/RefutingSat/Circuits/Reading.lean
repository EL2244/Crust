import Shared.Complexity.Circuit.Boolean

/-! # A small circuit reads few bits -/

namespace RefutingSat
open Complexity Finset

/-- A circuit with `S` gates reads at most `2 S + 1` bits. -/
theorem reads_few_bits {X : Type} [Bits X] {A : X → F2} {S : ℕ} (circ : HasCirc A S) :
    ∃ read : Finset (Idx X), #read ≤ 2 * S + 1 ∧ ∀ x y, (∀ j ∈ read, bit j x = bit j y) → A x = A y := by
  classical
  obtain ⟨s, le, wires, gates, out⟩ := hasCirc_F2.1 circ
  suffices ∃ T : Finset (Idx X), #T ≤ 2 * s ∧ ∀ w ∈ wires, ∃ own : Finset (Idx X), #own ≤ 1 ∧
      ∀ x y, (∀ j ∈ own ∪ T, bit j x = bit j y) → w x = w y by
    obtain ⟨T, few, all⟩ := this
    obtain ⟨own, one, same⟩ := all A out
    exact ⟨own ∪ T, (card_union_le ..).trans (by omega), same⟩
  clear out le
  induction gates with
  | start =>
    refine ⟨∅, le_rfl, ?_⟩
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [⟨{j}, le_rfl, by simp⟩, ⟨∅, by simp, by simp⟩]
  | gate op _ ha hb ih =>
    obtain ⟨T, few, all⟩ := ih
    obtain ⟨⟨a, one_a, same_a⟩, b, one_b, same_b⟩ := And.intro (all _ ha) (all _ hb)
    refine ⟨a ∪ b ∪ T, by grw [card_union_le, card_union_le]; omega, ?_⟩
    rintro w (rfl | old)
    · exact ⟨∅, by simp, fun x y h => congrArg₂ op (same_a x y (by grind)) (same_b x y (by grind))⟩
    · exact (all w old).imp fun own same => ⟨same.1, fun x y h => same.2 x y (by grind)⟩

end RefutingSat
