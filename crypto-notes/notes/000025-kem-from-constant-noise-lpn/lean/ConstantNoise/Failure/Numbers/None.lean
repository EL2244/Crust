import ConstantNoise.Failure.Certificates

/-! # The kernel's computation for no leading block -/

namespace ConstantNoise.Failure

theorem noneLeading_complete : noneLeading.complete 3 = true := by decide +kernel

theorem noneLeading_bound : value (noneLeading.bound 3) ≤ 27 / 100 / 2 ^ 120 := value_le 27 (by decide +kernel)

end ConstantNoise.Failure
