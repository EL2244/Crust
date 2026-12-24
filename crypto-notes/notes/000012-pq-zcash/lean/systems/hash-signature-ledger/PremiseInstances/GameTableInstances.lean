import Ledger.GamesAndForgeries
/-! A toy instance of game_win_forgery: a legal output whose calls are clean and which holds no forgery, so it
wins no game. The theorem free shows that the log of runs matters: with an empty log, the same signature is a forgery. -/
namespace PrunedLedger.GameTableInstance
open PrunedLedger PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
def an1 := anchor P H c1.pub
def a (runs : List (Run Nat)) : Out := ⟨c1, Y1, Y1, an1, an1, 6, [A.full H 0 n30], A.full H 0 n30, A.full H 1 n20, 2, 2,
  (A.full H 0 n30, A.avk, A.β 0), runs, 1001, q1, 2, [9], 1, 0, addr A 0, n5⟩
theorem legal : (a runs).Legal P H S ∧ NoForgery H S (a runs).runs (a runs).o.2.1 (a runs).X := by
  unfold Out.Legal Full.Of; decide +kernel
theorem cl : Clean H ((a runs).calls P H S) := clean_of (by decide +kernel)
theorem nowin : ¬ (a runs).Wins P H S := fun w => upTo_iff.1 (LedgerResults.game_win_forgery H S P_ok S_ok _) cl legal.1 w legal.2
theorem free : ¬ NoForgery H S (a []).runs (a []).o.2.1 (a []).X := by decide +kernel
end PrunedLedger.GameTableInstance
