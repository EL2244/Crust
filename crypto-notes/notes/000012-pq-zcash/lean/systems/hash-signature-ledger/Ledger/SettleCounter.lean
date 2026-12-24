import PrunedLedger.TwoMachineSimulation
import Ledger.HidingPotential
import Ledger.TermKeyDiscipline
/-! The loops that open nodes remove one entry of the table at each turn. They are called with the length of the
table as a counter, and any larger counter gives the same program. -/
namespace PrunedLedger.LedgerResults
open Hide
theorem pick_len {τ} [DecidableEq τ] {l : List (K τ Ref × Ref)} {p r l'} (h : pick l = some (p, r, l')) :
    l'.length + 1 = l.length := by
  obtain ⟨_, _, _, rfl, rfl, -⟩ := pick_some _ h; simp; omega
theorem settle_counter {τ} [DecidableEq τ] (k : St τ → O τ) : ∀ n σ, σ.tab.length ≤ n → settle (n + 1) σ k = settle n σ k
  | 0, σ, h => by simp [settle, List.length_eq_zero_iff.1 (Nat.le_zero.1 h), pick]
  | n + 1, σ, h => by
    rw [settle, settle]
    rcases e : pick σ.tab with _ | ⟨p, v | i, l⟩
    · rfl
    all_goals
      have := pick_len e
      dsimp only; congr; funext
      rw [settle_counter k n _ (by simp [St.put]; omega)]
theorem settleL_counter {α} (k : Split.LS → Split.LK α) : ∀ n s, s.tab.length ≤ n → Split.settleL (n + 1) s k = Split.settleL n s k
  | 0, s, h => by simp [Split.settleL, List.length_eq_zero_iff.1 (Nat.le_zero.1 h), pick]
  | n + 1, s, h => by
    rw [Split.settleL, Split.settleL]
    rcases e : pick s.tab with _ | ⟨p, v | i, l⟩
    · rfl
    all_goals
      have := pick_len e
      dsimp only; congr; funext
      rw [settleL_counter k n _ (by simp [Split.LS.put]; omega)]
theorem settle1_counter (H : Hash Nat) (k) : ∀ n σ, σ.tab.length ≤ n → settle1 H (n + 1) σ k = settle1 H n σ k
  | 0, σ, h => by simp [settle1, List.length_eq_zero_iff.1 (Nat.le_zero.1 h), pick]
  | n + 1, σ, h => by
    rw [settle1, settle1]
    rcases e : pick σ.tab with _ | ⟨p, v | i, l⟩
    · rfl
    · rfl
    · have := pick_len e
      dsimp only; rw [settle1_counter H k n _ (by simp [St.put]; omega)]
end PrunedLedger.LedgerResults
