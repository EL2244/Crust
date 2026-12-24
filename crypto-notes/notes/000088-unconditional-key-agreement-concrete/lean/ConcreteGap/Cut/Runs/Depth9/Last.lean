import ConcreteGap.Cut.Runs.Depth9.Rounds0To9

/-! # The rule of depth 9: the last step -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth9

tabulated agreements[47, 1] := fun i => [weights.agreement state9 i]

end ConcreteGap.Certificate.Depth9
