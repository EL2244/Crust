import ConcreteGap.Cut.Runs.Depth16.Rounds15To16

/-! # The rule of depth 16: the last step -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth16

tabulated agreements[71, 1] := fun i => [weights.agreement state16 i]

end ConcreteGap.Certificate.Depth16
