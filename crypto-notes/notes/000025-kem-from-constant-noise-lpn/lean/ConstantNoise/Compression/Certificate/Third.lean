import ConstantNoise.Compression.Numbers

/-! # The coded leaves in the third quarter of the tree

The long numbers have one byte for each coded leaf of a subtree. It chooses the parameter x in the bound for that leaf. -/

namespace ConstantNoise.Compression

theorem riskRLLLLL : root.right.left.left.left.left.left.RiskAtMost 13574 :=
  .check 0xfff6eeedf0ffffefdff0ffff

theorem riskRLLLLRL : root.right.left.left.left.left.right.left.RiskAtMost 6406 :=
  .check 0xffffebfde5e4fff1f5ffe2eaed

theorem riskRLLLLRR : root.right.left.left.left.left.right.right.RiskAtMost 37590 :=
  .check 0xfffffefffffff3fffff5f5e4eefffffff2fffff7f1f0fffffff2f1ffe5eefffff0fff0edfffff4eee3f5e5e3edfff2f6ffffffff

theorem riskRLLLLR : root.right.left.left.left.left.right.RiskAtMost 43996 := riskRLLLLRL.join riskRLLLLRR

theorem riskRLLLL : root.right.left.left.left.left.RiskAtMost 57570 := riskRLLLLL.join riskRLLLLR

theorem riskRLLLRLL : root.right.left.left.left.right.left.left.RiskAtMost 16949 :=
  .check 0xfff7f6f3fff5edffebffffffebe4ebe3f5e8ecf2fffff0

theorem riskRLLLRLR : root.right.left.left.left.right.left.right.RiskAtMost 34303 :=
  .check 0xfffffbfffef7f6fff2fffff6ffeceefffffff0f5f3e3eff0f1fffffffff1fcfef4f9efeffffdf0edf5ffffeaffede9ffeae0e4

theorem riskRLLLRL : root.right.left.left.left.right.left.RiskAtMost 51252 := riskRLLLRLL.join riskRLLLRLR

theorem riskRLLLRRL : root.right.left.left.left.right.right.left.RiskAtMost 25998 :=
  .check 0xffffffedfffffff6f3fcfffbf1eafff0ecffeefff8fffdf6fffffff7fff1e6fff5e8eae6fffff5feededf2f2ffffe8

theorem riskRLLLRRR : root.right.left.left.left.right.right.right.RiskAtMost 11929 :=
  .check 0xfffafffff2fffffef2fffbe6fdeded

theorem riskRLLLRR : root.right.left.left.left.right.right.RiskAtMost 37927 := riskRLLLRRL.join riskRLLLRRR

theorem riskRLLLR : root.right.left.left.left.right.RiskAtMost 89179 := riskRLLLRL.join riskRLLLRR

theorem riskRLLL : root.right.left.left.left.RiskAtMost 146749 := riskRLLLL.join riskRLLLR

theorem riskRLLRLLL : root.right.left.left.right.left.left.left.RiskAtMost 28779 :=
  .check 0xfff9fffffbfff0f2fffffff3fae5e4f5f1effffff4effcf8ffedffffffe0fff1eeffe5eae8ff

theorem riskRLLRLLR : root.right.left.left.right.left.left.right.RiskAtMost 20807 :=
  .check 0xfffff3fffffff4fffff9f5fff4fbeef2fffffffefff4edfffffef2fdfff4f2ffebffffedffe9edfaf4e6e7fceeffffff

theorem riskRLLRLL : root.right.left.left.right.left.left.RiskAtMost 49586 := riskRLLRLLL.join riskRLLRLLR

theorem riskRLLRLRL : root.right.left.left.right.left.right.left.RiskAtMost 21465 :=
  .check 0xfffffffff1fffff4fef3f2fffffbfffffff4fffcebf5f1eafbffffe9fffef2f8e9ffffffeaebffebe7

theorem riskRLLRLRR : root.right.left.left.right.left.right.right.RiskAtMost 7573 :=
  .check 0xfffcf8fff9f8f6

theorem riskRLLRLR : root.right.left.left.right.left.right.RiskAtMost 29038 := riskRLLRLRL.join riskRLLRLRR

theorem riskRLLRL : root.right.left.left.right.left.RiskAtMost 78624 := riskRLLRLL.join riskRLLRLR

theorem riskRLLRR : root.right.left.left.right.right.RiskAtMost 20155 :=
  .check 0xfbfffffff6fffffffafeeffffafffffcecfffffff5fffff0f9e7ebfffff6f5eae7f3ffffff

theorem riskRLLR : root.right.left.left.right.RiskAtMost 98779 := riskRLLRL.join riskRLLRR

theorem riskRLL : root.right.left.left.RiskAtMost 245528 := riskRLLL.join riskRLLR

theorem riskRLRLLLL : root.right.left.right.left.left.left.left.RiskAtMost 30584 :=
  .check 0xfffffff0fffffff0faf8f3f4f5fefffffaf3e8fff2edffe3ffebe8e0eafffffbfff4eafffce9efe7f1e8f0ffffe0

theorem riskRLRLLLR : root.right.left.right.left.left.left.right.RiskAtMost 22705 :=
  .check 0xfffffffefff0eff0fffffff8fffffbfff9e6fffffff0fbfaeefbe9ecfffaf1f4ebfffff0

theorem riskRLRLLL : root.right.left.right.left.left.left.RiskAtMost 53289 := riskRLRLLLL.join riskRLRLLLR

theorem riskRLRLLR : root.right.left.right.left.left.right.RiskAtMost 22897 :=
  .check 0xfffff7ffffffffeafffffefff9eafffafffcebfffffff3fde8eafff3e6f2

theorem riskRLRLL : root.right.left.right.left.left.RiskAtMost 76186 := riskRLRLLL.join riskRLRLLR

theorem riskRLRLR : root.right.left.right.left.right.RiskAtMost 11096 :=
  .check 0xfff5fffffff0fffffff5f5ffffffedfffef2ffe8

theorem riskRLRL : root.right.left.right.left.RiskAtMost 87282 := riskRLRLL.join riskRLRLR

theorem riskRLRR : root.right.left.right.right.RiskAtMost 7669 :=
  .check 0xfffbf6ffffffedfffbf2f7f3eb

theorem riskRLR : root.right.left.right.RiskAtMost 94951 := riskRLRL.join riskRLRR

theorem riskRL : root.right.left.RiskAtMost 340479 := riskRLL.join riskRLR

end ConstantNoise.Compression
