import FeeChannel.KernelTable
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem c0 : part oQ.H tb 0 = true := by rw [oQ_fast]; decide +kernel
theorem c1 : part oQ.H tb 1 = true := by rw [oQ_fast]; decide +kernel
theorem c2 : part oQ.H tb 2 = true := by rw [oQ_fast]; decide +kernel
theorem c3 : part oQ.H tb 3 = true := by rw [oQ_fast]; decide +kernel
theorem c4 : part oQ.H tb 4 = true := by rw [oQ_fast]; decide +kernel
theorem c5 : part oQ.H tb 5 = true := by rw [oQ_fast]; decide +kernel
theorem c6 : part oQ.H tb 6 = true := by rw [oQ_fast]; decide +kernel
theorem c7 : part oQ.H tb 7 = true := by rw [oQ_fast]; decide +kernel
theorem c8 : part oQ.H tb 8 = true := by rw [oQ_fast]; decide +kernel
theorem c9 : part oQ.H tb 9 = true := by rw [oQ_fast]; decide +kernel
theorem c10 : part oQ.H tb 10 = true := by rw [oQ_fast]; decide +kernel
theorem c11 : part oQ.H tb 11 = true := by rw [oQ_fast]; decide +kernel
theorem c12 : part oQ.H tb 12 = true := by rw [oQ_fast]; decide +kernel
theorem c13 : part oQ.H tb 13 = true := by rw [oQ_fast]; decide +kernel
theorem c14 : part oQ.H tb 14 = true := by rw [oQ_fast]; decide +kernel
theorem c15 : part oQ.H tb 15 = true := by rw [oQ_fast]; decide +kernel
theorem c16 : part oQ.H tb 16 = true := by rw [oQ_fast]; decide +kernel
theorem c17 : part oQ.H tb 17 = true := by rw [oQ_fast]; decide +kernel
theorem c18 : part oQ.H tb 18 = true := by rw [oQ_fast]; decide +kernel
theorem c19 : part oQ.H tb 19 = true := by rw [oQ_fast]; decide +kernel
theorem c20 : part oQ.H tb 20 = true := by rw [oQ_fast]; decide +kernel
theorem c21 : part oQ.H tb 21 = true := by rw [oQ_fast]; decide +kernel
theorem c22 : part oQ.H tb 22 = true := by rw [oQ_fast]; decide +kernel
theorem c23 : part oQ.H tb 23 = true := by rw [oQ_fast]; decide +kernel
theorem c24 : part oQ.H tb 24 = true := by rw [oQ_fast]; decide +kernel
theorem c25 : part oQ.H tb 25 = true := by rw [oQ_fast]; decide +kernel
theorem c26 : part oQ.H tb 26 = true := by rw [oQ_fast]; decide +kernel
theorem c27 : part oQ.H tb 27 = true := by rw [oQ_fast]; decide +kernel
theorem c28 : part oQ.H tb 28 = true := by rw [oQ_fast]; decide +kernel
theorem c29 : part oQ.H tb 29 = true := by rw [oQ_fast]; decide +kernel
theorem c30 : part oQ.H tb 30 = true := by rw [oQ_fast]; decide +kernel
theorem c31 : part oQ.H tb 31 = true := by rw [oQ_fast]; decide +kernel
theorem c32 : part oQ.H tb 32 = true := by rw [oQ_fast]; decide +kernel
theorem partA : ∀ i ∈ range' 0 33, part oQ.H tb i = true := by
  simp only [range', forall_mem_cons, Nat.reduceAdd, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32]; simp
end LedgerRules.Safe.Node
