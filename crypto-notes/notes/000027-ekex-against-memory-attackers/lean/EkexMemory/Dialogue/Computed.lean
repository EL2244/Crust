import EkexMemory.Definitions.StrategyTable
import EkexMemory.Dialogue.Counting

/-!
# The numbers of the strategy

The kernel evaluates the paper's numbers s_*, κ₁ and κ₂, for a field of 53 elements.
-/

namespace EkexMemory

theorem strategy_right (a : Bool) :
    7371792 / 10 ^ 7 ≤ strategy.keeps (1 / 53) a a .initial ∧ strategy.keeps (1 / 53) a a .initial ≤ 7371793 / 10 ^ 7 := by
  rw [Counts.keeps_right]
  decide +kernel

theorem strategy_wrong (a : Bool) : strategy.keeps (1 / 53) a (!a) .initial ≤ 6185 / 10 ^ 7 := by
  refine (Counts.keeps_wrong strategy a).trans ?_
  cases a <;> decide +kernel

theorem strategy_risk (a : Bool) : strategy.risk (1 / 53) a .initial .nothing ≤ 216 / 10 ^ 5 := by
  rw [← Counts.odds_initial]
  refine (Counts.risk_le a strategy _ one_pos _).trans ?_
  cases a <;> decide +kernel

end EkexMemory
