import ConstantNoise.Failure.Certificates

/-! # The kernel's computation for two leading blocks -/

namespace ConstantNoise.Failure

theorem twoLeading_complete : twoLeading.complete 1 = true := by decide +kernel

theorem twoLeading_bound : value (twoLeading.bound 1) ≤ 198 / 100 / 2 ^ 120 := value_le 198 (by decide +kernel)

end ConstantNoise.Failure
