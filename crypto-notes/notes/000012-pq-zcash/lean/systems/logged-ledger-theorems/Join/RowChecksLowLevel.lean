import Join.RowDefinitions
set_option exponentiation.threshold 2000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace LoggedLedger
theorem r31_64_4a_ok : r31_64_4a.Holds := by unfold r31_64_4a; nrow
theorem r31_64_4b_ok : r31_64_4b.Holds := by unfold r31_64_4b; nrow
theorem r31_60_4a_ok : r31_60_4a.Holds := by unfold r31_60_4a; nrow
theorem r31_60_4b_ok : r31_60_4b.Holds := by unfold r31_60_4b; nrow
theorem r31_64_1a_ok : r31_64_1a.Holds := by unfold r31_64_1a; nrow
theorem r31_64_1b_ok : r31_64_1b.Holds := by unfold r31_64_1b; nrow
end LoggedLedger
