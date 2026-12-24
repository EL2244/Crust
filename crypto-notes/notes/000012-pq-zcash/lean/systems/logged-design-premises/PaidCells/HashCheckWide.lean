import PaidCells.HashCheck
/-! No pair on 62 bytes among the calls that the finder on witnesses lists. -/
set_option exponentiation.threshold 2000
set_option linter.deprecated false
namespace PaidCells
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems PayingToy LoggedLedger.NarrowNodeRig.Mixed
set_option maxRecDepth 100000 in
theorem c0 : chk vw (.vk (num 48 0) :: wide0 spH a0 y0) id (n0 (oc spH a0 y0)) (n0 (op spH a0 y0)) = true := by
  unfold vw; rw [mix_parts]; decide +kernel
end PaidCells
