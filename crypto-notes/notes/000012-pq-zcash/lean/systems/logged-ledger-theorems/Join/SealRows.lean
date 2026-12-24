import Join.SealGame
/-! All rows have room with κ inside the maximum. -/
set_option exponentiation.threshold 2000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace LoggedLedger
noncomputable def s35_60_1a : NRow := ⟨6593, 528, 40, 60, 62, 1111, 202, 1, 60, 455, ⟨2, 2, 2, 0.038, 0.106, 0.856⟩, ⟨3, 2, 2, 0.045, 0.107, 0.848⟩, (454, 165, 23), (3182, 1786, 228), (1684, 946, 122), (1194, 671, 88), (998, 561, 74), (936, 527, 69), 15.46, 201 / 2 ^ 14, 10169 / 2 ^ 108, 14901 / 2 ^ 106, 14547 / 2 ^ 107, 7451 / 2 ^ 125, 1.0718 * 2 ^ 111, 3993 / 2 ^ 13, 1 / 2 ^ 1⟩
noncomputable def s35_60_4a : NRow := ⟨6593, 528, 40, 60, 62, 1101, 202, 4, 60, 455, ⟨2, 2, 2, 0.038, 0.105, 0.857⟩, ⟨2, 2, 2, 0.047, 0.105, 0.848⟩, (454, 167, 23), (4061, 1820, 228), (2149, 964, 122), (1523, 684, 88), (1273, 572, 74), (1194, 537, 69), 15.46, 201 / 2 ^ 14, 10181 / 2 ^ 107, 7439 / 2 ^ 104, 14485 / 2 ^ 106, 14879 / 2 ^ 125, 1.0718 * 2 ^ 110, 31895 / 2 ^ 16, 1 / 2 ^ 1⟩
noncomputable def s36_64_1b : NRow := ⟨6593, 132, 40, 60, 62, 1049, 114, 1, 64, 468, ⟨11, 12, 2, 0.079, 0.178, 0.743⟩, ⟨40, 41, 30, 0.438, 0.3, 0.262⟩, (215, 97, 44), (352, 511, 591), (164, 238, 275), (103, 149, 172), (79, 113, 130), (71, 102, 117), 52.56, 113 / 2 ^ 14, 11091 / 2 ^ 121, 11785 / 2 ^ 119, 13867 / 2 ^ 121, 6155 / 2 ^ 138, 1.8661 * 2 ^ 104, 5743 / 2 ^ 33, 1 / 2 ^ 20⟩
theorem s35_60_1a_ok : s35_60_1a.Holds := by unfold s35_60_1a; nrow
theorem s35_60_4a_ok : s35_60_4a.Holds := by unfold s35_60_4a; nrow
theorem s36_64_1b_ok : s36_64_1b.Holds := by unfold s36_64_1b; nrow
noncomputable def srows : List NRow := [s35_60_1a, s35_60_4a, s36_64_1b] ++ nrows
theorem srows_values : (srows.take 3).map (fun r => (r.ch, r.cap, r.K, r.bits, r.D, r.t, r.dg, r.cm)) =
    [(1, 60, 455, 1111, 6593, 40, 60, 62), (4, 60, 455, 1101, 6593, 40, 60, 62), (1, 64, 468, 1049, 6593, 40, 60, 62)] ∧
    (srows.take 3).map (·.level) = [1 / 2 ^ 1, 1 / 2 ^ 1, 1 / 2 ^ 20] := ⟨rfl, rfl⟩
theorem srows_sealed : ∀ r ∈ srows, r.Sealed r.level := by
  have a : ∀ r ∈ srows, r.Holds := List.forall_mem_append.mpr ⟨by simp [s35_60_1a_ok, s35_60_4a_ok, s36_64_1b_ok], nrows_hold⟩
  have b : ∀ r ∈ srows, 1 / 2 ^ 133 ≤ r.m ∧ r.goal + r.ch * r.T1 / 2 ^ 127 + 11 * (r.T1 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤ r.level := by
    norm_num [srows, s35_60_1a, s35_60_4a, s36_64_1b, nrows, r31_64_4a, r31_64_4b, r31_60_4a, r31_60_4b, r31_64_1a, r31_64_1b,
      r31_60_1a, r31_60_1b, r36_64_4a, r36_64_4b, r36_60_4a, r36_60_4b, i36a, i36b, i36c, i36d, n0_64_4a, n0_64_4b, n0_60_4a,
      n0_60_4b, n0_64_1a, n0_64_1b, n0_60_1a, n0_60_1b]
  exact fun r m => ⟨a r m, (b r m).1, (b r m).2⟩
end LoggedLedger
