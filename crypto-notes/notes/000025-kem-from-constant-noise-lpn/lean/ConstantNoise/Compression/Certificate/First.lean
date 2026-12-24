import ConstantNoise.Compression.Numbers

/-! # The coded leaves in the first quarter of the tree

The long numbers have one byte for each coded leaf of a subtree. It chooses the parameter x in the bound for that leaf. -/

namespace ConstantNoise.Compression

theorem riskLLLLL : root.left.left.left.left.left.RiskAtMost 2721 :=
  .check 0xedffffffffffffffffff

theorem riskLLLLRL : root.left.left.left.left.right.left.RiskAtMost 5627 :=
  .check 0xeefffff7f7f8ffffff

theorem riskLLLLRR : root.left.left.left.left.right.right.RiskAtMost 45729 :=
  .check (2 ^ 448 * 0xfffeffeefff3f2 +
    0xefecf2f3fff9f7ffefffffe8fffffffbf4f5fff0ffffecfffffff0fffffffff0f2e9ffecfffff1ffffffeaffffffe7f1eef3ffe4eeedeff3)

theorem riskLLLLR : root.left.left.left.left.right.RiskAtMost 51356 := riskLLLLRL.join riskLLLLRR

theorem riskLLLL : root.left.left.left.left.RiskAtMost 54077 := riskLLLLL.join riskLLLLR

theorem riskLLLRLL : root.left.left.left.right.left.left.RiskAtMost 8526 :=
  .check 0xf8e8ecfff0ffffe3e6f2ffff

theorem riskLLLRLRL : root.left.left.left.right.left.right.left.RiskAtMost 10091 :=
  .check 0xf5f1ebfff2ffffe8fffffff7ffffffffe5ed

theorem riskLLLRLRR : root.left.left.left.right.left.right.right.RiskAtMost 52616 :=
  .check (2 ^ 448 * 0xffffffec +
    0xfffff6fff5f5ffffffebffedeafffdeceeecfff5efe9f3f7f4f6ffffffefffffffffffebf3fff5fffff5ffffffedffffffffebffffffffff)

theorem riskLLLRLR : root.left.left.left.right.left.right.RiskAtMost 62707 := riskLLLRLRL.join riskLLLRLRR

theorem riskLLLRL : root.left.left.left.right.left.RiskAtMost 71233 := riskLLLRLL.join riskLLLRLR

theorem riskLLLRRLL : root.left.left.left.right.right.left.left.RiskAtMost 22043 :=
  .check 0xffeeeeeff7ffffecffffffeaffffffffecffffffffffeb

theorem riskLLLRRLR : root.left.left.left.right.right.left.right.RiskAtMost 45022 :=
  .check (2 ^ 448 * 0xfffe +
    0xfffff6e6fffffdfff8f4fffdf5e7ffebffffffffedf6f6edfffbf3f1ffe9f1f1f0e9f4fffde6fee5e7fcf3f5fbeefffffffff3ffffffffff)

theorem riskLLLRRL : root.left.left.left.right.right.left.RiskAtMost 67065 := riskLLLRRLL.join riskLLLRRLR

theorem riskLLLRRRLL : root.left.left.left.right.right.right.left.left.RiskAtMost 29304 :=
  .check 0xfffffafff1e8fffceae7fff4fffff4f0e8ffe1e4f5f3f2f5ffff

theorem riskLLLRRRLR : root.left.left.left.right.right.right.left.right.RiskAtMost 26761 :=
  .check 0xffffffffeffffffcedfffafff0f0f5f9f9fffafdecfffaeefff2fffffdf1edffe7ffffe9ffffff

theorem riskLLLRRRL : root.left.left.left.right.right.right.left.RiskAtMost 56065 := riskLLLRRRLL.join riskLLLRRRLR

theorem riskLLLRRRR : root.left.left.left.right.right.right.right.RiskAtMost 26313 :=
  .check 0xfffffafffffbffecf5ffffffffffffffeefffef2f3ede9fffffff6f4fcf0f2fbf2e8fff7f2f2fafffff6ffffff

theorem riskLLLRRR : root.left.left.left.right.right.right.RiskAtMost 82378 := riskLLLRRRL.join riskLLLRRRR

theorem riskLLLRR : root.left.left.left.right.right.RiskAtMost 149443 := riskLLLRRL.join riskLLLRRR

theorem riskLLLR : root.left.left.left.right.RiskAtMost 220676 := riskLLLRL.join riskLLLRR

theorem riskLLL : root.left.left.left.RiskAtMost 274753 := riskLLLL.join riskLLLR

theorem riskLLRLLL : root.left.left.right.left.left.left.RiskAtMost 16371 :=
  .check 0xfff6f7ffe5ffffedffffffebefffff

theorem riskLLRLLRL : root.left.left.right.left.left.right.left.RiskAtMost 13375 :=
  .check 0xffeef1f2ecffffe9fffffff1ffffffffece5

theorem riskLLRLLRR : root.left.left.right.left.left.right.right.RiskAtMost 36587 :=
  .check (2 ^ 448 * 0xffff +
    0xfffcf8f0fffff9fff7f9fff9f8f0ffedfffffffff0fbebe6fff6ebf0ffe2f5f0eaf0fffffef4f2e7eff7f7f4fcf2ffffffffeeffffffffff)

theorem riskLLRLLR : root.left.left.right.left.left.right.RiskAtMost 49962 := riskLLRLLRL.join riskLLRLLRR

theorem riskLLRLL : root.left.left.right.left.left.RiskAtMost 66333 := riskLLRLLL.join riskLLRLLR

theorem riskLLRLRLL : root.left.left.right.left.right.left.left.RiskAtMost 24368 :=
  .check 0xffffecf6e7f2fffdeae9eaf6f6f0ffffeeffffffffffe6ffffffffffff

theorem riskLLRLRLRL : root.left.left.right.left.right.left.right.left.RiskAtMost 13129 :=
  .check 0xfffffffff9f4fffcf3f4fff4fffffdeae5ffe8e5efece6ebffff

theorem riskLLRLRLRR : root.left.left.right.left.right.left.right.right.RiskAtMost 22492 :=
  .check 0xffffffedfffcfce8fffbeaf8efeefefff2fee6fffbf6faeffffffffae8ffe8fffff1ffffff

theorem riskLLRLRLR : root.left.left.right.left.right.left.right.RiskAtMost 35621 := riskLLRLRLRL.join riskLLRLRLRR

theorem riskLLRLRL : root.left.left.right.left.right.left.RiskAtMost 59989 := riskLLRLRLL.join riskLLRLRLR

theorem riskLLRLRRLL : root.left.left.right.left.right.right.left.left.RiskAtMost 22835 :=
  .check 0xfefcffe5fffeefe9f1f3fffff3f8ffeafffff4fffffffff8f5fff3ffffe5e1

theorem riskLLRLRRLR : root.left.left.right.left.right.right.left.right.RiskAtMost 16334 :=
  .check 0xfffffff1ffffedfff3ecfffffffffbfefdf4fcf4e2fff6effef0ebf7ffffff

theorem riskLLRLRRL : root.left.left.right.left.right.right.left.RiskAtMost 39169 := riskLLRLRRLL.join riskLLRLRRLR

theorem riskLLRLRRR : root.left.left.right.left.right.right.right.RiskAtMost 17162 :=
  .check 0xffffffffeefffffdfff3f6f1fbfffffefff1eafffffff6fcebe5fff3f2eae5

theorem riskLLRLRR : root.left.left.right.left.right.right.RiskAtMost 56331 := riskLLRLRRL.join riskLLRLRRR

theorem riskLLRLR : root.left.left.right.left.right.RiskAtMost 116320 := riskLLRLRL.join riskLLRLRR

theorem riskLLRL : root.left.left.right.left.RiskAtMost 182653 := riskLLRLL.join riskLLRLR

theorem riskLLRRLLL : root.left.left.right.right.left.left.left.RiskAtMost 20045 :=
  .check 0xf9fff4faf4fff6ecfff4fffffaeeedffedffffe7feeeeeffece7fbf7edf3f4ffffff

theorem riskLLRRLLRL : root.left.left.right.right.left.left.right.left.RiskAtMost 28099 :=
  .check 0xffffffedfef0e8ffe6e7fff8f4f1edffffeafffffffcf7f7fff6ffffedffffffe1

theorem riskLLRRLLRR : root.left.left.right.right.left.left.right.right.RiskAtMost 16417 :=
  .check 0xfffffffffffff2fafffffff9fffff9ffeef5ffffffeff7eeebffedf4f4fc

theorem riskLLRRLLR : root.left.left.right.right.left.left.right.RiskAtMost 44516 := riskLLRRLLRL.join riskLLRRLLRR

theorem riskLLRRLL : root.left.left.right.right.left.left.RiskAtMost 64561 := riskLLRRLLL.join riskLLRRLLR

theorem riskLLRRLRLL : root.left.left.right.right.left.right.left.left.RiskAtMost 22445 :=
  .check 0xfff5ffffeffff3f8fffffcecfff2e7fff7e7e5eafffae5efeeecfafcfffff1ffffffff

theorem riskLLRRLRLR : root.left.left.right.right.left.right.left.right.RiskAtMost 20649 :=
  .check 0xfffffff4f7fffffffbf7e6fffffeffedf1fffff5f4ffeaffff

theorem riskLLRRLRL : root.left.left.right.right.left.right.left.RiskAtMost 43094 := riskLLRRLRLL.join riskLLRRLRLR

theorem riskLLRRLRR : root.left.left.right.right.left.right.right.RiskAtMost 14736 :=
  .check 0xfffffffff0fffffffff6fffff4eefff2fce8f4faff

theorem riskLLRRLR : root.left.left.right.right.left.right.RiskAtMost 57830 := riskLLRRLRL.join riskLLRRLRR

theorem riskLLRRL : root.left.left.right.right.left.RiskAtMost 122391 := riskLLRRLL.join riskLLRRLR

theorem riskLLRRRLL : root.left.left.right.right.right.left.left.RiskAtMost 30322 :=
  .check 0xffffffffffffeffffffbedffffebf4ececfffffdfff6fffff3eff1ffeef3ffecfffffffff7fff9eefff7f3e7fff0f0eceaecf5

theorem riskLLRRRLR : root.left.left.right.right.right.left.right.RiskAtMost 9283 :=
  .check 0xfffffdfffffcffffebfff0f2ff

theorem riskLLRRRL : root.left.left.right.right.right.left.RiskAtMost 39605 := riskLLRRRLL.join riskLLRRRLR

theorem riskLLRRRR : root.left.left.right.right.right.right.RiskAtMost 4894 :=
  .check 0xfffffefffff2fcf6

theorem riskLLRRR : root.left.left.right.right.right.RiskAtMost 44499 := riskLLRRRL.join riskLLRRRR

theorem riskLLRR : root.left.left.right.right.RiskAtMost 166890 := riskLLRRL.join riskLLRRR

theorem riskLLR : root.left.left.right.RiskAtMost 349543 := riskLLRL.join riskLLRR

theorem riskLL : root.left.left.RiskAtMost 624296 := riskLLL.join riskLLR

end ConstantNoise.Compression
