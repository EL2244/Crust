import ConstantNoise.Failure.Certificates

/-! # The kernel's computation for three leading blocks -/

namespace ConstantNoise.Failure

theorem threeLeading_complete : threeLeading.complete 0 = true := by decide +kernel

theorem threeLeading_bound : value (threeLeading.bound 0) ≤ 205 / 100 / 2 ^ 120 := value_le 205 (by decide +kernel)

end ConstantNoise.Failure
