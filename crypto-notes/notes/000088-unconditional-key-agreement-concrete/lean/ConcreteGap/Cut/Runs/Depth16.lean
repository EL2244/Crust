import ConcreteGap.Cut.Certificate.Result
import ConcreteGap.Cut.Runs.Depth16.Last

/-! # A rule of depth 16 that makes a vertex bichromatic with probability at most 0.123 -/

namespace ConcreteGap.Certificate.Depth16

theorem checked : weights.Checked := ⟨by decide +kernel, chances.correct, toFine.correct, toCoarse.correct⟩

theorem hasRule : MarkovField.HasRule ⟨1.404468, 0.494036, 0.05⟩ 16 0.123 := by
  have sound : weights.Sound _ start := checked.start everyone.correct (by decide +kernel) _
  have sound : weights.Sound _ state0 := sound.next pinned.correct table0.correct routes0 _
  have sound : weights.Sound _ state1 := sound.next pinned.correct table1.correct routes1 _
  have sound : weights.Sound _ state2 := sound.next pinned.correct table2.correct routes2 _
  have sound : weights.Sound _ state3 := sound.next pinned.correct table3.correct routes3 _
  have sound : weights.Sound _ state4 := sound.next pinned.correct table4.correct routes4 _
  have sound : weights.Sound _ state5 := sound.next pinned.correct table5.correct routes5 _
  have sound : weights.Sound _ state6 := sound.next pinned.correct table6.correct routes6 _
  have sound : weights.Sound _ state7 := sound.next pinned.correct table7.correct routes7 _
  have sound : weights.Sound _ state8 := sound.next pinned.correct table8.correct routes8 _
  have sound : weights.Sound _ state9 := sound.next pinned.correct table9.correct routes9 _
  have sound : weights.Sound _ state10 := sound.next pinned.correct table10.correct routes10 _
  have sound : weights.Sound _ state11 := sound.next pinned.correct table11.correct routes11 _
  have sound : weights.Sound _ state12 := sound.next pinned.correct table12.correct routes12 _
  have sound : weights.Sound _ state13 := sound.next pinned.correct table13.correct routes13 _
  have sound : weights.Sound _ state14 := sound.next pinned.correct table14.correct routes14 _
  have sound : weights.Sound _ state15 := sound.next pinned.correct table15.correct routes15 _
  have sound : weights.Sound _ state16 := sound.next pinned.correct table16.correct routes16 _
  have rule := sound.hasRule agreements.correct 16 0.123 (by decide +kernel)
  simpa only [weights, grid, Rat.cast_ofScientific] using rule

end ConcreteGap.Certificate.Depth16
