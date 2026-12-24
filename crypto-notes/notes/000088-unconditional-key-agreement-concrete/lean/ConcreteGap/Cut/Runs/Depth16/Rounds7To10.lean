import ConcreteGap.Cut.Runs.Depth16.Rounds0To6

/-! # The rule of depth 16: rounds 7 to 10 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth16

hint route7 := planRound grid.toFormat stage7 stage6
hint mirror7 := planMirror grid.toFormat stage7 stage6.top
def comb7 : Nat := stage7.comb grid.toFormat stage6.top
theorem routes7 : weights.routesWork stage7 state6.stage route7 mirror7 comb7 := by decide +kernel
tabulated table7[75, 1] := weights.nextRow state6 stage7 route7 comb7
def state7 : State := ⟨stage7, stage7.pairTop stage6, pinned, table7, comb7, mirror7, 87⟩

hint route8 := planRound grid.toFormat stage8 stage7
hint mirror8 := planMirror grid.toFormat stage8 stage7.top
def comb8 : Nat := stage8.comb grid.toFormat stage7.top
theorem routes8 : weights.routesWork stage8 state7.stage route8 mirror8 comb8 := by decide +kernel
tabulated table8[75, 1] := weights.nextRow state7 stage8 route8 comb8
def state8 : State := ⟨stage8, stage8.pairTop stage7, pinned, table8, comb8, mirror8, 86⟩

hint route9 := planRound grid.toFormat stage9 stage8
hint mirror9 := planMirror grid.toFormat stage9 stage8.top
def comb9 : Nat := stage9.comb grid.toFormat stage8.top
theorem routes9 : weights.routesWork stage9 state8.stage route9 mirror9 comb9 := by decide +kernel
tabulated table9[75, 1] := weights.nextRow state8 stage9 route9 comb9
def state9 : State := ⟨stage9, stage9.pairTop stage8, pinned, table9, comb9, mirror9, 84⟩

hint route10 := planRound grid.toFormat stage10 stage9
hint mirror10 := planMirror grid.toFormat stage10 stage9.top
def comb10 : Nat := stage10.comb grid.toFormat stage9.top
theorem routes10 : weights.routesWork stage10 state9.stage route10 mirror10 comb10 := by decide +kernel
tabulated table10[74, 1] := weights.nextRow state9 stage10 route10 comb10
def state10 : State := ⟨stage10, stage10.pairTop stage9, pinned, table10, comb10, mirror10, 83⟩

end ConcreteGap.Certificate.Depth16
