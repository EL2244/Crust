import Join.RowDefinitions
set_option exponentiation.threshold 2000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace LoggedLedger
theorem r31_60_1a_ok : r31_60_1a.Holds := by unfold r31_60_1a; nrow
theorem r31_60_1b_ok : r31_60_1b.Holds := by unfold r31_60_1b; nrow
theorem r36_64_4a_ok : r36_64_4a.Holds := by unfold r36_64_4a; nrow
theorem r36_64_4b_ok : r36_64_4b.Holds := by unfold r36_64_4b; nrow
theorem r36_60_4a_ok : r36_60_4a.Holds := by unfold r36_60_4a; nrow
theorem r36_60_4b_ok : r36_60_4b.Holds := by unfold r36_60_4b; nrow
end LoggedLedger
