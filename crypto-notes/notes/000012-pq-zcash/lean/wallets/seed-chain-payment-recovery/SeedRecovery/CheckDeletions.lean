import SeedRecovery.HonestRun
/-! Deletions in Check and in sd: each strands a line. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List
set_option maxRecDepth 100000
def x1 : Sc × BT Nat × Sc := eval% scn 1
theorem w1 : wins 1 Sc.strand true x1 = true := by decide +kernel
def x3 : Sc × BT Nat × Sc := eval% scn 3
theorem w3 : wins 3 Sc.strand true x3 = true := by decide +kernel
def x4 : Sc × BT Nat × Sc := eval% scn 4
theorem w4 : wins 4 Sc.strand true x4 = true := by decide +kernel
def x5 : Sc × BT Nat × Sc := eval% scn 5
theorem w5 : wins 5 Sc.strand true x5 = true := by decide +kernel
def x7 : Sc × BT Nat × Sc := eval% scn 7
theorem w7 : wins 7 Sc.strand true x7 = true := by decide +kernel
def x8 : Sc × BT Nat × Sc := eval% scn 8
theorem w8 : wins 8 Sc.strand true x8 = true := by decide +kernel
def x9 : Sc × BT Nat × Sc := eval% scn 9
theorem w9 : wins 9 Sc.strand true x9 = true := by decide +kernel
def x14 : Sc × BT Nat × Sc := eval% scn 14
theorem w14 : wins 14 Sc.strand true x14 = true := by decide +kernel
def x15 : Sc × BT Nat × Sc := eval% scn 15
theorem w15 : wins 15 Sc.strand true x15 = true := by decide +kernel
def x16 : Sc × BT Nat × Sc := eval% scn 16
theorem w16 : wins 16 Sc.strand true x16 = true := by decide +kernel
def x30 : Sc × BT Nat × Sc := eval% scn 30
theorem w30 : wins 30 Sc.strand true x30 = true := by decide +kernel
def x31 : Sc × BT Nat × Sc := eval% scn 31
theorem w31 : wins 31 Sc.strand true x31 = true := by decide +kernel
theorem check_falls : ∀ k ∈ [1, 3, 4, 5, 7, 8, 9, 14, 15, 16, 30, 31], Falls k := by
  simp only [forall_mem_cons]; exact ⟨falls w1, falls w3, falls w4, falls w5, falls w7, falls w8, falls w9, falls w14, falls w15, falls w16, falls w30, falls w31, nofun⟩
end LedgerRules.Safe.Ex
#print axioms LedgerRules.Safe.Ex.check_falls
