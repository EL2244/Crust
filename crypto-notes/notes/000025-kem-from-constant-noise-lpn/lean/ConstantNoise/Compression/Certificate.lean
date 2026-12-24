import ConstantNoise.Compression.Certificate.First
import ConstantNoise.Compression.Certificate.Second
import ConstantNoise.Compression.Certificate.Third
import ConstantNoise.Compression.Certificate.Fourth

/-! # The sum over all 2164 coded leaves is below 2^-131.5 -/

namespace ConstantNoise.Compression

theorem meanRisk_tree : meanRisk tree (.pure 56) ≤ 1480000 / 2 ^ 152 := by
  have whole := (riskLL.join riskLR).join (riskRL.join riskRR)
  simp only [Site.RiskAtMost, root, ← tree_eq] at whole
  exact (whole _ bounds_root inRange_root).trans (by norm_num)

end ConstantNoise.Compression
