import CommitFirst.ConstantsRuntimeTests
/-! lvOk of the certified rows' levels, in the kernel. -/
namespace CommitFirst.ByteVerifier
set_option maxRecDepth 100000
set_option Elab.async false
theorem lv14 : lvOk 7 14 = true := by decide +kernel
theorem lv13 : lvOk 7 13 = true := by decide +kernel
theorem lv17 : lvOk 5 17 = true := by decide +kernel
theorem lv4 : lvOk 3 4 = true ∧ lvOk 0 1 = true := by decide +kernel
end CommitFirst.ByteVerifier
