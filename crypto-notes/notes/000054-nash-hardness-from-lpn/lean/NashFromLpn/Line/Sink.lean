import NashFromLpn.Statements

/-! # A single line has one solution -/

namespace NashFromLpn

theorem sink_is_only_solution : SinkIsOnlySolution := by
  rintro I x t ⟨first, meter, edge, last, isolated⟩ y
  obtain ⟨no_predecessor, moves⟩ := I.source
  by_cases on_line : ∃ u ≤ t, y = x u
  · obtain ⟨u, le, rfl⟩ := on_line
    -- The meter tells the vertices apart, and only the two neighbors of `x u` matter.
    have := meter u le
    have := meter t le_rfl
    have := meter (u + 1)
    have := meter (u - 1)
    have := edge u
    have := edge (u - 1)
    unfold MeteredLine.IsSolution Line.IsEnd
    cases u <;> grind
  · obtain ⟨succ, pred, zero⟩ := isolated y (by simpa using on_line)
    simpa [MeteredLine.IsSolution, Line.IsEnd, succ, pred, zero] using fun h => on_line ⟨t, le_rfl, h⟩

end NashFromLpn
