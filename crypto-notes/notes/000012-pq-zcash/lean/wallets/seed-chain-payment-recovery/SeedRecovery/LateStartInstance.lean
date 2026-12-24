import SeedRecovery.PinSizeInstance
/-! The hypotheses of funds_pin_late at the page's sizes, on a chain that a node with the extra leaf from genesis refuses. -/
namespace LedgerRules.Safe.PageSizes
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam Lean
set_option maxRecDepth 100000
@[irreducible] def sL : SP Nat := eval% (storyP wN 16 4242).getD {}
/-- ledger II from height 16: blocks 7 and 15 have no extra leaf, and the digest at height 4 is neither 0 nor the value of a call that the run lists -/
theorem late_page_run : GivesP wN sL ((BP wN).live (· == 1)) ∧ [7, 15, 23].map (fun h => ((lvP wN sL).getD h []).length) = [0, 0, 1] ∧
    (runP wN 16 (mbX wN.o (exX wN.o (FP wN 16).at' 8 (ixN wN) (lnN wN) (bkP wN sL)) sL.cm)).isNone ∧
    lanes wN sL = [(4, 2, false, false, false), (18, 1, false, false, true), (19, 1, true, false, false), (20, 1, false, true, true), (34, 1, false, false, true), (50, 1, false, false, true)] :=
  ⟨givesLate (t := eval% BT.of wN.k (dP wN sL)) (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
#guard (storyP wB 16 (wB.n 4242)).any fun s => goodP wB s ((BP wB).live (· == 1)) (· == 1) (BT.of wB.k (dP wB s))
#print axioms late_page_run
end LedgerRules.Safe.PageSizes
