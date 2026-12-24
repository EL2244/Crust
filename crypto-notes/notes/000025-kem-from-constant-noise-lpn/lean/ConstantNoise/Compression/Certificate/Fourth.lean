import ConstantNoise.Compression.Numbers

/-! # The coded leaves in the fourth quarter of the tree

The long numbers have one byte for each coded leaf of a subtree. It chooses the parameter x in the bound for that leaf. -/

namespace ConstantNoise.Compression

theorem riskRRLLLLL : root.right.right.left.left.left.left.left.RiskAtMost 35629 :=
  .check 0xfffffffff9e9fdfffff1ffebe8ffffffeefff5edf3e8e5fdfffffff0fffdebf3e8ebfbf6f0f3f5ffe9ffedf8ffe2dfe2

theorem riskRRLLLLR : root.right.right.left.left.left.left.right.RiskAtMost 11821 :=
  .check 0xfffff0fffffdf5ffffffffeffffff2faf7ffeeeeffe8

theorem riskRRLLLL : root.right.right.left.left.left.left.RiskAtMost 47450 := riskRRLLLLL.join riskRRLLLLR

theorem riskRRLLLR : root.right.right.left.left.left.right.RiskAtMost 17306 :=
  .check 0xfffdfffffffbfffffde8fff7f1ffe9fa

theorem riskRRLLL : root.right.right.left.left.left.RiskAtMost 64756 := riskRRLLLL.join riskRRLLLR

theorem riskRRLLR : root.right.right.left.left.right.RiskAtMost 7358 :=
  .check 0xfffffffffff6fce9e7

theorem riskRRLL : root.right.right.left.left.RiskAtMost 72114 := riskRRLLL.join riskRRLLR

theorem riskRRLR : root.right.right.left.right.RiskAtMost 2895 :=
  .check 0xfffffffff1eb

theorem riskRRL : root.right.right.left.RiskAtMost 75009 := riskRRLL.join riskRRLR

theorem riskRRR : root.right.right.right.RiskAtMost 2 :=
  .check 0x0

theorem riskRR : root.right.right.RiskAtMost 75011 := riskRRL.join riskRRR

end ConstantNoise.Compression
