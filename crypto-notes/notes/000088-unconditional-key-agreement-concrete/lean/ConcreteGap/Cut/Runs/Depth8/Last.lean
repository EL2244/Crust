import ConcreteGap.Cut.Runs.Depth8.Rounds0To8

/-! # The rule of depth 8: the last step -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth8

tabulated agreements[46, 1] := fun i => [weights.agreement state8 i]

end ConcreteGap.Certificate.Depth8
