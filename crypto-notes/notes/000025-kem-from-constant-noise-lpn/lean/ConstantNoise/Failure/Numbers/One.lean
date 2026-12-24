import ConstantNoise.Failure.Certificates

/-! # The kernel's computation for one leading block -/

namespace ConstantNoise.Failure

theorem oneLeading_complete : oneLeading.complete 2 = true := by decide +kernel

theorem oneLeading_bound : value (oneLeading.bound 2) ≤ 48 / 100 / 2 ^ 120 := value_le 48 (by decide +kernel)

end ConstantNoise.Failure
