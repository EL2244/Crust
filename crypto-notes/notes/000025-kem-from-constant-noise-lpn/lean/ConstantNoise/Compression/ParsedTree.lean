import ConstantNoise.Definitions.Compression

/-! # The tree, written out

Many of the kernel's computations run over the tree. They use a copy that is written out node by node, so that the kernel has
to read the file only once, when it compares the copy with the original. -/

namespace ConstantNoise

deriving instance DecidableEq, Lean.ToExpr for Tree

@[irreducible] noncomputable def parsedTree : Tree 14 := eval% tree

theorem tree_eq : tree = parsedTree := by decide +kernel

end ConstantNoise
