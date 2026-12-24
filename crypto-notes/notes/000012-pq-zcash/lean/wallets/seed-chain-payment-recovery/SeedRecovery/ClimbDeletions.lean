import SeedRecovery.HonestRun
/-! Deletions in the climb; fee note; Accept; idle tests; signatures with no press; no floor rows; Decaps errs. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List
set_option maxRecDepth 100000
def x10 : Sc × BT Nat × Sc := eval% scn 10
theorem w10 : wins 10 Sc.strand true x10 = true := by decide +kernel
def x11 : Sc × BT Nat × Sc := eval% scn 11
theorem w11 : wins 11 Sc.strand true x11 = true := by decide +kernel
def x12 : Sc × BT Nat × Sc := eval% scn 12
theorem w12 : wins 12 Sc.strand true x12 = true := by decide +kernel
def x13 : Sc × BT Nat × Sc := eval% scn 13
theorem w13 : wins 13 Sc.strand true x13 = true := by decide +kernel
def x17 : Sc × BT Nat × Sc := eval% scn 17
theorem w17 : wins 17 Sc.strand true x17 = true := by decide +kernel
def x2 : Sc × BT Nat × Sc := eval% scn 2
theorem w2 : wins 2 Sc.lost true x2 = true := by decide +kernel
def x6 : Sc × BT Nat × Sc := eval% scn 6
theorem w6 : wins 6 (fun a s => s.unread a && !s.strand a) true x6 = true := by decide +kernel
def x21 : Sc × BT Nat × Sc := eval% scn 21
theorem w21 : wins 21 Sc.fake false x21 = true := by decide +kernel
def x23 : Sc × BT Nat × Sc := eval% scn 23
theorem w23 : wins 23 Sc.fake false x23 = true := by decide +kernel
def x24 : Sc × BT Nat × Sc := eval% scn 24
theorem w24 : wins 24 Sc.fake false x24 = true := by decide +kernel
def x26 : Sc × BT Nat × Sc := eval% scn 26
theorem w26 : wins 26 Sc.fake false x26 = true := by decide +kernel
def x40 : Sc × BT Nat × Sc := eval% scn 40
theorem w40 : wins 40 Sc.strand false x40 = true := by decide +kernel
/-! idle on these scripts: nothing bad with the test deleted (18: X != 0; 20, 25: one more true credit) -/
def x18 : Sc × BT Nat × Sc := eval% scn 18
theorem w18 : wins 18 (fun a s => !anyBad a s && ncr a s == 1) true x18 = true := by decide +kernel
def x20 : Sc × BT Nat × Sc := eval% scn 20
theorem w20 : wins 20 (fun a s => !anyBad a s && ncr a s == ncr [] s + 1) false x20 = true := by decide +kernel
def x25 : Sc × BT Nat × Sc := eval% scn 25
theorem w25 : wins 25 (fun a s => !anyBad a s && ncr a s == ncr [] s + 1) false x25 = true := by decide +kernel
def x0 : Sc × BT Nat × Sc := eval% scn 0
theorem w0 : wins 0 (fun a s => !anyBad a s && ncr a s == 2) false x0 = true := by decide +kernel
def x19 : Sc × BT Nat × Sc := eval% scn 19
/-- one signature made with no press plants a parent -/
theorem w19 : (x19.1.good [19] x19.2.1 && x19.1.prs.all (·.ok []) && !x19.1.signed && x19.1.strand []) = true := by decide +kernel
def x32 : Sc × BT Nat × Sc := eval% scn 32
/-- the node without the floor rows accepts a form on a fork that lacks the parent -/
theorem w32 : (x32.2.1.ok kD (x32.1.D [32]) && x32.1.node && x32.1.h1 [] && !x32.1.floor && x32.1.strand []) = true := by decide +kernel
theorem climb_falls : ∀ k ∈ [10, 11, 12, 13, 17], Falls k := by
  simp only [forall_mem_cons]; exact ⟨falls w10, falls w11, falls w12, falls w13, falls w17, nofun⟩
end LedgerRules.Safe.Ex
#print axioms LedgerRules.Safe.Ex.climb_falls
