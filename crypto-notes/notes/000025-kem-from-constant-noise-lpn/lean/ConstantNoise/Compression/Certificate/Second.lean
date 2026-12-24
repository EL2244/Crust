import ConstantNoise.Compression.Numbers

/-! # The coded leaves in the second quarter of the tree

The long numbers have one byte for each coded leaf of a subtree. It chooses the parameter x in the bound for that leaf. -/

namespace ConstantNoise.Compression

theorem riskLRLLLL : root.left.right.left.left.left.left.RiskAtMost 8344 :=
  .check 0xfffeeafff8ffffe2e9ecffff

theorem riskLRLLLRL : root.left.right.left.left.left.right.left.RiskAtMost 11634 :=
  .check 0xfff5f2f7eae5f7fdfffff2ffffffffe1ea

theorem riskLRLLLRR : root.left.right.left.left.left.right.right.RiskAtMost 53958 :=
  .check (2 ^ 448 * 0xff +
    0xfffffae9fefffcf4fffdfde8f2fffffff3fffdfaf5ffeaf4ffe7fffff8e6e7ffeee4fffff3ffeaecffffe6e6e4fef4e7fffff4ffffffffff)

theorem riskLRLLLR : root.left.right.left.left.left.right.RiskAtMost 65592 := riskLRLLLRL.join riskLRLLLRR

theorem riskLRLLL : root.left.right.left.left.left.RiskAtMost 73936 := riskLRLLLL.join riskLRLLLR

theorem riskLRLLRLL : root.left.right.left.left.right.left.left.RiskAtMost 18253 :=
  .check 0xfffffaffedf9fff9ebf6ffebf1ecebe9f5faf1f2ffffffe8

theorem riskLRLLRLR : root.left.right.left.left.right.left.right.RiskAtMost 35753 :=
  .check (2 ^ 448 * 0xffff +
    0xfffffffff0faeff7fffffffff4fdffebf2eef0fff6f4e5f4edf4f1fffffffefff7effff9f1f4edffffffeef1ffebffffe8fdf6f1ffececfe)

theorem riskLRLLRL : root.left.right.left.left.right.left.RiskAtMost 54006 := riskLRLLRLL.join riskLRLLRLR

theorem riskLRLLRRL : root.left.right.left.left.right.right.left.RiskAtMost 35839 :=
  .check 0xfffffcfafae9fff6fff9fcfafffff0feedf3fffef1ede3fffff1fffffaf6ede8fffffee6f9f0e9edecfcfffff0faf2f7fffff7ffffffe4

theorem riskLRLLRRR : root.left.right.left.left.right.right.right.RiskAtMost 13238 :=
  .check 0xffffffffeefffffef5e9fffffaf2e9fff4faffeaffff

theorem riskLRLLRR : root.left.right.left.left.right.right.RiskAtMost 49077 := riskLRLLRRL.join riskLRLLRRR

theorem riskLRLLR : root.left.right.left.left.right.RiskAtMost 103083 := riskLRLLRL.join riskLRLLRR

theorem riskLRLL : root.left.right.left.left.RiskAtMost 177019 := riskLRLLL.join riskLRLLR

theorem riskLRLRLLL : root.left.right.left.right.left.left.left.RiskAtMost 23523 :=
  .check 0xfffffff7fcfbf1fce9e4fbfef3fdf5fde9fffffffff6eaffe7ffffe6e1fdf2f4ffe6effcff

theorem riskLRLRLLRL : root.left.right.left.right.left.left.right.left.RiskAtMost 17036 :=
  .check 0xfefffff9fff2f2fffffdeefff0e7fff9ece9e9fffbf3eff4f2f0fcffffeaffffffff

theorem riskLRLRLLRR : root.left.right.left.right.left.left.right.right.RiskAtMost 12537 :=
  .check 0xfffffff8ebfffffff6f0fffff6ffededfffff3f2ffe4

theorem riskLRLRLLR : root.left.right.left.right.left.left.right.RiskAtMost 29573 := riskLRLRLLRL.join riskLRLRLLRR

theorem riskLRLRLL : root.left.right.left.right.left.left.RiskAtMost 53096 := riskLRLRLLL.join riskLRLRLLR

theorem riskLRLRLRL : root.left.right.left.right.left.right.left.RiskAtMost 27630 :=
  .check 0xfffefffffff1fffffaf5f9f5ecf4ebeefffffffae7fffffff1effff3f0fff7fffffffffffff7f7ffffeff5ffe0f7e5eee8ff

theorem riskLRLRLRR : root.left.right.left.right.left.right.right.RiskAtMost 10158 :=
  .check 0xfffffffffff2fffffcfbf9f2ff

theorem riskLRLRLR : root.left.right.left.right.left.right.RiskAtMost 37788 := riskLRLRLRL.join riskLRLRLRR

theorem riskLRLRL : root.left.right.left.right.left.RiskAtMost 90884 := riskLRLRLL.join riskLRLRLR

theorem riskLRLRRLL : root.left.right.left.right.right.left.left.RiskAtMost 26391 :=
  .check 0xfffdf8fffff6ffecf5fffffffafffffff2fff7ebfbede4fffffceffff8edfaf8ffffeef4fcf7ffffe3

theorem riskLRLRRLR : root.left.right.left.right.right.left.right.RiskAtMost 3485 :=
  .check 0xfffffefef1f2

theorem riskLRLRRL : root.left.right.left.right.right.left.RiskAtMost 29876 := riskLRLRRLL.join riskLRLRRLR

theorem riskLRLRRR : root.left.right.left.right.right.right.RiskAtMost 7742 :=
  .check 0xffffffffec

theorem riskLRLRR : root.left.right.left.right.right.RiskAtMost 37618 := riskLRLRRL.join riskLRLRRR

theorem riskLRLR : root.left.right.left.right.RiskAtMost 128502 := riskLRLRL.join riskLRLRR

theorem riskLRL : root.left.right.left.RiskAtMost 305521 := riskLRLL.join riskLRLR

theorem riskLRRLLLL : root.left.right.right.left.left.left.left.RiskAtMost 29926 :=
  .check 0xfffff7f0e6fffff0fffdeffffff8eeffe8fffff2fde7e6ffffecece8f8f2f5fffffff8eef4f0f0f2ffffffe2e4

theorem riskLRRLLLR : root.left.right.right.left.left.left.right.RiskAtMost 20081 :=
  .check 0xfffffefffffff3fffcf9fff4f1fffffff4fffffdebfffff3edeef9fffdfff0f3eefff9f9fff6fffff7f0ecffedec

theorem riskLRRLLL : root.left.right.right.left.left.left.RiskAtMost 50007 := riskLRRLLLL.join riskLRRLLLR

theorem riskLRRLLRL : root.left.right.right.left.left.right.left.RiskAtMost 28171 :=
  .check 0xfffffdfffff0eff7fffffff1fffff9fcf4ebffffffffeafff6f5fde4ecfffff2edeffffff4ffffff

theorem riskLRRLLRR : root.left.right.right.left.left.right.right.RiskAtMost 2848 :=
  .check 0xfffffffffaee

theorem riskLRRLLR : root.left.right.right.left.left.right.RiskAtMost 31019 := riskLRRLLRL.join riskLRRLLRR

theorem riskLRRLL : root.left.right.right.left.left.RiskAtMost 81026 := riskLRRLLL.join riskLRRLLR

theorem riskLRRLR : root.left.right.right.left.right.RiskAtMost 27499 :=
  .check 0xffffffeefffffffcf0fffffff9fdf1fafffffefff0f4ffffffecf7f2e4fff2e7ed

theorem riskLRRL : root.left.right.right.left.RiskAtMost 108525 := riskLRRLL.join riskLRRLR

theorem riskLRRR : root.left.right.right.right.RiskAtMost 11388 :=
  .check 0xfffcfffffff6fffffff9f0fffdf3e9fffffcfeedffff

theorem riskLRR : root.left.right.right.RiskAtMost 119913 := riskLRRL.join riskLRRR

theorem riskLR : root.left.right.RiskAtMost 425434 := riskLRL.join riskLRR

end ConstantNoise.Compression
