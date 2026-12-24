import ConcreteGap.Cut.Runs.Depth16.Rounds11To14

/-! # The rule of depth 16: rounds 15 to 16 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth16

hint route15 := planRound grid.toFormat stage15 stage14
hint mirror15 := planMirror grid.toFormat stage15 stage14.top
def comb15 : Nat := stage15.comb grid.toFormat stage14.top
theorem routes15 : weights.routesWork stage15 state14.stage route15 mirror15 comb15 := by decide +kernel
tabulated table15[72, 1] := weights.nextRow state14 stage15 route15 comb15
def state15 : State := ⟨stage15, stage15.pairTop stage14, pinned, table15, comb15, mirror15, 76⟩

hint route16 := planRound grid.toFormat stage16 stage15
hint mirror16 := planMirror grid.toFormat stage16 stage15.top
def comb16 : Nat := stage16.comb grid.toFormat stage15.top
theorem routes16 : weights.routesWork stage16 state15.stage route16 mirror16 comb16 := by decide +kernel
tabulated table16[72, 1] := weights.nextRow state15 stage16 route16 comb16
def state16 : State := ⟨stage16, stage16.pairTop stage15, pinned, table16, comb16, mirror16, 73⟩

end ConcreteGap.Certificate.Depth16
