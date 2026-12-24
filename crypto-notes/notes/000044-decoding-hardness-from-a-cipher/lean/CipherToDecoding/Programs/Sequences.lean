import CipherToDecoding.Programs.Rules

/-!
# One program at each scale
-/

namespace CipherToDecoding
open Complexity Filter Matrix

/-- Small programs can be chosen at every scale, each with at least one node. -/
theorem SmallProgram.exists_programs {X K : ℕ → Type} [∀ s, Bits (X s)] {f : ∀ s, X s → K s → F2} (h : SmallProgram f) :
    ∃ (cost width : ℕ → ℕ) (P : ∀ s, Program (X s) (cost s) (width s)) (out : ∀ s, Matrix (K s) (P s).Node F2),
      Small cost ∧ Feasible width ∧ (Few fun s => (P s).Node) ∧
        ∀ᶠ s in atTop, (fun x => out s *ᵥ (P s).value x) = f s := by
  obtain ⟨cost, width, small_cost, feasible_width, h⟩ := h
  have each (s) : ∃ P : Program (X s) (cost s + 1) (width s + 1), Nonempty P.Node ∧ ∃ out : Matrix (K s) P.Node F2,
      HasProgram (f s) (cost s) (width s) → (fun x => out *ᵥ P.value x) = f s := by
    let idle : Program (X s) (cost s + 1) (width s + 1) := ⟨Unit, 0, 0, 0, fun _ _ => .const 0, fun _ _ _ _ => rfl,
      by simp, by simp, by simp, by simp⟩
    by_cases has : HasProgram (f s) (cost s) (width s)
    swap
    · exact ⟨idle, ⟨()⟩, 0, fun h => (has h).elim⟩
    obtain ⟨P, out, computes⟩ := has.mono (Nat.le_succ _) (Nat.le_succ _)
    rcases isEmpty_or_nonempty P.Node with empty | nonempty
    · exact ⟨idle, ⟨()⟩, 0, fun _ => funext fun x => by
        rw [computes, zero_mulVec, Subsingleton.elim (P.value x) 0, mulVec_zero]⟩
    · exact ⟨P, nonempty, out, fun _ => (funext computes).symm⟩
  choose P nonempty out computes using each
  exact ⟨_, _, P, out, small_cost.succ, feasible_width.succ, .of_card (feasible_width.succ.mono fun s => (P s).card_le),
    h.mono computes⟩

end CipherToDecoding
