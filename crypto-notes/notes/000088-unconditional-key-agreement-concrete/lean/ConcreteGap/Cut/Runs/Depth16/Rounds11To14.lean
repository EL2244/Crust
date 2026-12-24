import ConcreteGap.Cut.Runs.Depth16.Rounds7To10

/-! # The rule of depth 16: rounds 11 to 14 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth16

hint route11 := planRound grid.toFormat stage11 stage10
hint mirror11 := planMirror grid.toFormat stage11 stage10.top
def comb11 : Nat := stage11.comb grid.toFormat stage10.top
theorem routes11 : weights.routesWork stage11 state10.stage route11 mirror11 comb11 := by decide +kernel
tabulated table11[74, 1] := weights.nextRow state10 stage11 route11 comb11
def state11 : State := ⟨stage11, stage11.pairTop stage10, pinned, table11, comb11, mirror11, 81⟩

hint route12 := planRound grid.toFormat stage12 stage11
hint mirror12 := planMirror grid.toFormat stage12 stage11.top
def comb12 : Nat := stage12.comb grid.toFormat stage11.top
theorem routes12 : weights.routesWork stage12 state11.stage route12 mirror12 comb12 := by decide +kernel
tabulated table12[74, 1] := weights.nextRow state11 stage12 route12 comb12
def state12 : State := ⟨stage12, stage12.pairTop stage11, pinned, table12, comb12, mirror12, 80⟩

hint route13 := planRound grid.toFormat stage13 stage12
hint mirror13 := planMirror grid.toFormat stage13 stage12.top
def comb13 : Nat := stage13.comb grid.toFormat stage12.top
theorem routes13 : weights.routesWork stage13 state12.stage route13 mirror13 comb13 := by decide +kernel
tabulated table13[73, 1] := weights.nextRow state12 stage13 route13 comb13
def state13 : State := ⟨stage13, stage13.pairTop stage12, pinned, table13, comb13, mirror13, 78⟩

hint route14 := planRound grid.toFormat stage14 stage13
hint mirror14 := planMirror grid.toFormat stage14 stage13.top
def comb14 : Nat := stage14.comb grid.toFormat stage13.top
theorem routes14 : weights.routesWork stage14 state13.stage route14 mirror14 comb14 := by decide +kernel
tabulated table14[73, 1] := weights.nextRow state13 stage14 route14 comb14
def state14 : State := ⟨stage14, stage14.pairTop stage13, pinned, table14, comb14, mirror14, 77⟩

end ConcreteGap.Certificate.Depth16
