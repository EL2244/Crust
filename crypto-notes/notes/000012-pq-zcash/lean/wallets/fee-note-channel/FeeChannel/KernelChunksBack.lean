import FeeChannel.KernelTable
namespace LedgerRules.Safe.Node
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
theorem c33 : part oQ.H tb 33 = true := by rw [oQ_fast]; decide +kernel
theorem c34 : part oQ.H tb 34 = true := by rw [oQ_fast]; decide +kernel
theorem c35 : part oQ.H tb 35 = true := by rw [oQ_fast]; decide +kernel
theorem c36 : part oQ.H tb 36 = true := by rw [oQ_fast]; decide +kernel
theorem c37 : part oQ.H tb 37 = true := by rw [oQ_fast]; decide +kernel
theorem c38 : part oQ.H tb 38 = true := by rw [oQ_fast]; decide +kernel
theorem c39 : part oQ.H tb 39 = true := by rw [oQ_fast]; decide +kernel
theorem c40 : part oQ.H tb 40 = true := by rw [oQ_fast]; decide +kernel
theorem c41 : part oQ.H tb 41 = true := by rw [oQ_fast]; decide +kernel
theorem c42 : part oQ.H tb 42 = true := by rw [oQ_fast]; decide +kernel
theorem c43 : part oQ.H tb 43 = true := by rw [oQ_fast]; decide +kernel
theorem c44 : part oQ.H tb 44 = true := by rw [oQ_fast]; decide +kernel
theorem c45 : part oQ.H tb 45 = true := by rw [oQ_fast]; decide +kernel
theorem c46 : part oQ.H tb 46 = true := by rw [oQ_fast]; decide +kernel
theorem c47 : part oQ.H tb 47 = true := by rw [oQ_fast]; decide +kernel
theorem c48 : part oQ.H tb 48 = true := by rw [oQ_fast]; decide +kernel
theorem c49 : part oQ.H tb 49 = true := by rw [oQ_fast]; decide +kernel
theorem c50 : part oQ.H tb 50 = true := by rw [oQ_fast]; decide +kernel
theorem c51 : part oQ.H tb 51 = true := by rw [oQ_fast]; decide +kernel
theorem c52 : part oQ.H tb 52 = true := by rw [oQ_fast]; decide +kernel
theorem c53 : part oQ.H tb 53 = true := by rw [oQ_fast]; decide +kernel
theorem c54 : part oQ.H tb 54 = true := by rw [oQ_fast]; decide +kernel
theorem c55 : part oQ.H tb 55 = true := by rw [oQ_fast]; decide +kernel
theorem c56 : part oQ.H tb 56 = true := by rw [oQ_fast]; decide +kernel
theorem c57 : part oQ.H tb 57 = true := by rw [oQ_fast]; decide +kernel
theorem partB : ∀ i ∈ range' 33 25, part oQ.H tb i = true := by
  simp only [range', forall_mem_cons, Nat.reduceAdd, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57]; simp
end LedgerRules.Safe.Node
