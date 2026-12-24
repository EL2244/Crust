import Join.RowDefinitions
set_option exponentiation.threshold 2000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace LoggedLedger
theorem n0_64_4a_ok : n0_64_4a.Holds := by unfold n0_64_4a r31_60_1b; nrow0
theorem n0_64_4b_ok : n0_64_4b.Holds := by unfold n0_64_4b r31_60_1b; nrow0
theorem n0_60_4a_ok : n0_60_4a.Holds := by unfold n0_60_4a r31_60_1b; nrow0
theorem n0_60_4b_ok : n0_60_4b.Holds := by unfold n0_60_4b r31_60_1b; nrow0
theorem n0_64_1a_ok : n0_64_1a.Holds := by unfold n0_64_1a r31_60_1b; nrow0
theorem n0_64_1b_ok : n0_64_1b.Holds := by unfold n0_64_1b r31_60_1b; nrow0
theorem n0_60_1a_ok : n0_60_1a.Holds := by unfold n0_60_1a r31_60_1b; nrow0
theorem n0_60_1b_ok : n0_60_1b.Holds := by unfold n0_60_1b r31_60_1b; nrow0
end LoggedLedger
