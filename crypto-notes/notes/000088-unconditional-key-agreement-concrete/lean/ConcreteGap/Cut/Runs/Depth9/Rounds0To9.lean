import ConcreteGap.Cut.Runs.Depth9.Rule

/-! # The rule of depth 9: rounds 0 to 9 -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace ConcreteGap.Certificate.Depth9

hint route0 := planRound grid.toFormat stage0 .silent
hint mirror0 := planMirror grid.toFormat stage0 0
def comb0 : Nat := stage0.comb grid.toFormat 0
theorem routes0 : weights.routesWork stage0 start.stage route0 mirror0 comb0 := by decide +kernel
tabulated table0[51, 35] := weights.nextRow start stage0 route0 comb0
def state0 : State := ⟨stage0, stage0.pairTop .silent, pinned, table0, comb0, mirror0, 61⟩

hint route1 := planRound grid.toFormat stage1 stage0
hint mirror1 := planMirror grid.toFormat stage1 stage0.top
def comb1 : Nat := stage1.comb grid.toFormat stage0.top
theorem routes1 : weights.routesWork stage1 state0.stage route1 mirror1 comb1 := by decide +kernel
tabulated table1[50, 7] := weights.nextRow state0 stage1 route1 comb1
def state1 : State := ⟨stage1, stage1.pairTop stage0, pinned, table1, comb1, mirror1, 58⟩

hint route2 := planRound grid.toFormat stage2 stage1
hint mirror2 := planMirror grid.toFormat stage2 stage1.top
def comb2 : Nat := stage2.comb grid.toFormat stage1.top
theorem routes2 : weights.routesWork stage2 state1.stage route2 mirror2 comb2 := by decide +kernel
tabulated table2[50, 2] := weights.nextRow state1 stage2 route2 comb2
def state2 : State := ⟨stage2, stage2.pairTop stage1, pinned, table2, comb2, mirror2, 57⟩

hint route3 := planRound grid.toFormat stage3 stage2
hint mirror3 := planMirror grid.toFormat stage3 stage2.top
def comb3 : Nat := stage3.comb grid.toFormat stage2.top
theorem routes3 : weights.routesWork stage3 state2.stage route3 mirror3 comb3 := by decide +kernel
tabulated table3[49, 2] := weights.nextRow state2 stage3 route3 comb3
def state3 : State := ⟨stage3, stage3.pairTop stage2, pinned, table3, comb3, mirror3, 56⟩

hint route4 := planRound grid.toFormat stage4 stage3
hint mirror4 := planMirror grid.toFormat stage4 stage3.top
def comb4 : Nat := stage4.comb grid.toFormat stage3.top
theorem routes4 : weights.routesWork stage4 state3.stage route4 mirror4 comb4 := by decide +kernel
tabulated table4[49, 1] := weights.nextRow state3 stage4 route4 comb4
def state4 : State := ⟨stage4, stage4.pairTop stage3, pinned, table4, comb4, mirror4, 55⟩

hint route5 := planRound grid.toFormat stage5 stage4
hint mirror5 := planMirror grid.toFormat stage5 stage4.top
def comb5 : Nat := stage5.comb grid.toFormat stage4.top
theorem routes5 : weights.routesWork stage5 state4.stage route5 mirror5 comb5 := by decide +kernel
tabulated table5[49, 1] := weights.nextRow state4 stage5 route5 comb5
def state5 : State := ⟨stage5, stage5.pairTop stage4, pinned, table5, comb5, mirror5, 54⟩

hint route6 := planRound grid.toFormat stage6 stage5
hint mirror6 := planMirror grid.toFormat stage6 stage5.top
def comb6 : Nat := stage6.comb grid.toFormat stage5.top
theorem routes6 : weights.routesWork stage6 state5.stage route6 mirror6 comb6 := by decide +kernel
tabulated table6[49, 1] := weights.nextRow state5 stage6 route6 comb6
def state6 : State := ⟨stage6, stage6.pairTop stage5, pinned, table6, comb6, mirror6, 53⟩

hint route7 := planRound grid.toFormat stage7 stage6
hint mirror7 := planMirror grid.toFormat stage7 stage6.top
def comb7 : Nat := stage7.comb grid.toFormat stage6.top
theorem routes7 : weights.routesWork stage7 state6.stage route7 mirror7 comb7 := by decide +kernel
tabulated table7[48, 1] := weights.nextRow state6 stage7 route7 comb7
def state7 : State := ⟨stage7, stage7.pairTop stage6, pinned, table7, comb7, mirror7, 52⟩

hint route8 := planRound grid.toFormat stage8 stage7
hint mirror8 := planMirror grid.toFormat stage8 stage7.top
def comb8 : Nat := stage8.comb grid.toFormat stage7.top
theorem routes8 : weights.routesWork stage8 state7.stage route8 mirror8 comb8 := by decide +kernel
tabulated table8[48, 1] := weights.nextRow state7 stage8 route8 comb8
def state8 : State := ⟨stage8, stage8.pairTop stage7, pinned, table8, comb8, mirror8, 51⟩

hint route9 := planRound grid.toFormat stage9 stage8
hint mirror9 := planMirror grid.toFormat stage9 stage8.top
def comb9 : Nat := stage9.comb grid.toFormat stage8.top
theorem routes9 : weights.routesWork stage9 state8.stage route9 mirror9 comb9 := by decide +kernel
tabulated table9[48, 1] := weights.nextRow state8 stage9 route9 comb9
def state9 : State := ⟨stage9, stage9.pairTop stage8, pinned, table9, comb9, mirror9, 50⟩

end ConcreteGap.Certificate.Depth9
