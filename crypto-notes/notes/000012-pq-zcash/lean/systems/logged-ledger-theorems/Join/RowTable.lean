import Join.RowChecksLowLevel
import Join.RowChecksHighLevel
import Join.RowChecksIntermediate
import Join.RowChecksGround
namespace LoggedLedger
noncomputable def nrows : List NRow := [r31_64_4a, r31_64_4b, r31_60_4a, r31_60_4b, r31_64_1a, r31_64_1b, r31_60_1a, r31_60_1b, r36_64_4a, r36_64_4b, r36_60_4a, r36_60_4b, i36a, i36b, i36c, i36d, n0_64_4a, n0_64_4b, n0_60_4a, n0_60_4b, n0_64_1a, n0_64_1b, n0_60_1a, n0_60_1b]
theorem nrows_hold : ∀ r ∈ nrows, r.Holds := by
  simp only [nrows, List.forall_mem_cons]
  exact ⟨r31_64_4a_ok, r31_64_4b_ok, r31_60_4a_ok, r31_60_4b_ok, r31_64_1a_ok, r31_64_1b_ok, r31_60_1a_ok, r31_60_1b_ok, r36_64_4a_ok, r36_64_4b_ok, r36_60_4a_ok, r36_60_4b_ok, i36a_ok, i36b_ok, i36c_ok, i36d_ok, n0_64_4a_ok, n0_64_4b_ok, n0_60_4a_ok, n0_60_4b_ok, n0_64_1a_ok, n0_64_1b_ok, n0_60_1a_ok, n0_60_1b_ok, by simp⟩
end LoggedLedger
