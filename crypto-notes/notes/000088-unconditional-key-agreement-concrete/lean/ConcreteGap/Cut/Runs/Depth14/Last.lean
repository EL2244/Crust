import ConcreteGap.Cut.Runs.Depth14.Rounds9To14

/-! # The rule of depth 14: the last step -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth14

tabulated agreements[60, 1] := fun i => [weights.agreement state14 i]

end ConcreteGap.Certificate.Depth14
