import LedgerSpec.Derivations
/-! Lean builds the case split and the equation lemmas of step on first use. These two statements make it do so here, once, for the files that import this one. -/
namespace PrimeDesign
set_option maxHeartbeats 1600000 in
theorem step_split (c : Cfg) {Hi : Hist} (w : Wit Hi) (l r) (h : step c w l r ≠ step c w l r) : False := by
  unfold step at h; split at h <;> exact h rfl
set_option maxHeartbeats 1600000 in
theorem step_eqs (c : Cfg) {Hi : Hist} : step (Hi := Hi) c .rangeEmpty none none = pure (.range 0) := by simp only [step]
end PrimeDesign
