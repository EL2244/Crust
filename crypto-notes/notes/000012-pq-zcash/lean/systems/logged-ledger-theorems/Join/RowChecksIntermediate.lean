import Join.RowDefinitions
set_option exponentiation.threshold 2000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace LoggedLedger
theorem i36a_ok : i36a.Holds := by unfold i36a r31_64_1a; nrow
theorem i36b_ok : i36b.Holds := by unfold i36b r31_64_1b; nrow
theorem i36c_ok : i36c.Holds := by unfold i36c r31_60_1a; nrow
theorem i36d_ok : i36d.Holds := by unfold i36d r31_60_1b; nrow
end LoggedLedger
