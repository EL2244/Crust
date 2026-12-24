import CommitFirst.ClosedFrontAdmission
import MidRowLowerPart
import MidRowUpperPart
import FastRowLowerPart
import FastRowUpperPart
import ShortRowLowerPart
import ShortRowUpperPart
/-! The three-tree rows meet `Cert`: the rounds of the opening at 2^-132, with the ground bits shown. -/
namespace CommitFirst.ByteVerifier
set_option maxRecDepth 100000
/-- 14,11,6855,21,1490,16374,22,65,7,7,1,0,0,0,4,4,3,8,4230,19,34,34,181,16,1,4:1,1,0,0,3 -/
def fMid : Sh := ⟨14, 11, 214, 7, 21, 1490, 16374, 22, 65, 7, 7, 4, 3, 8, 132, 6, 19, 34, 34, 181, 16, 1, 1, 0, 0, 3, 11, 103⟩
theorem fMid_ok : fMid.ok 261 118 126 12 := by decide +kernel
theorem fMid_cert : fMid.Cert := ⟨_, _, _, _, fMid_ok, SampledLists.MidRowsLower.row, SampledLists.MidRowsUpper.row⟩
theorem fMid_img (B : LayoutChecks.DB) (h : B.d.NI = 11 ∧ B.d.RD = 103) : (shL [14,11,6855,21,1490,16374,22,65,7,7,1,0,0,0,4,4,3,8,4230,19,34,34,181,16,1,4, 1,1,0,0,3] B).Cert := by
  unfold shL; rw [h.1, h.2]; exact fMid_cert
#print axioms fMid_img
/-- 14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4:1,1,0,0,3 -/
def fFast : Sh := ⟨14, 14, 234, 7, 19, 1145, 14116, 17, 65, 7, 7, 4, 3, 9, 136, 5, 18, 31, 32, 175, 10, 1, 1, 0, 0, 3, 11, 103⟩
theorem fFast_ok : fFast.ok 261 118 126 12 := by decide +kernel
theorem fFast_cert : fFast.Cert := ⟨_, _, _, _, fFast_ok, SampledLists.FastRowsLower.row, SampledLists.FastRowsUpper.row⟩
theorem fFast_img (B : LayoutChecks.DB) (h : B.d.NI = 11 ∧ B.d.RD = 103) : (shL [14,14,7495,19,1145,14116,17,65,7,7,1,0,0,0,4,4,3,9,4357,18,31,32,175,10,1,4, 1,1,0,0,3] B).Cert := by
  unfold shL; rw [h.1, h.2]; exact fFast_cert
#print axioms fFast_img
/-- 13,10,6566,22,1525,17548,23,65,7,7,1,0,0,0,4,4,3,8,4165,19,33,34,181,16,1,4:1,1,0,0,3 -/
def fShort : Sh := ⟨13, 10, 205, 6, 22, 1525, 17548, 23, 65, 7, 7, 4, 3, 8, 130, 5, 19, 33, 34, 181, 16, 1, 1, 0, 0, 3, 11, 110⟩
theorem fShort_ok : fShort.ok 261 118 126 12 := by decide +kernel
theorem fShort_cert : fShort.Cert := ⟨_, _, _, _, fShort_ok, SampledLists.ShortRowsLower.row, SampledLists.ShortRowsUpper.row⟩
theorem fShort_img (B : LayoutChecks.DB) (h : B.d.NI = 11 ∧ B.d.RD = 110) : (shL [13,10,6566,22,1525,17548,23,65,7,7,1,0,0,0,4,4,3,8,4165,19,33,34,181,16,1,4, 1,1,0,0,3] B).Cert := by
  unfold shL; rw [h.1, h.2]; exact fShort_cert
#print axioms fShort_img
end CommitFirst.ByteVerifier
