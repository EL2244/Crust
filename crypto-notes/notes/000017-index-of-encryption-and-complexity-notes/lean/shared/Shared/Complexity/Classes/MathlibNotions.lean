import Shared.Complexity.Definitions.Classes

/-! # Trees and languages in Mathlib's terms -/

namespace Complexity

/-- A language is one of Mathlib's languages over the alphabet of bits. -/
theorem lang_eq_language : Lang = Language Bool := rfl

/-- A tree as one of Mathlib's, with trivial labels. -/
def Tree.toBinaryTree : Tree → BinaryTree Unit
  | .nil => .nil
  | .node l r => .node () l.toBinaryTree r.toBinaryTree

/-- The shape of one of Mathlib's trees. -/
def Tree.ofBinaryTree : BinaryTree Unit → Tree
  | .nil => .nil
  | .node _ l r => .node (ofBinaryTree l) (ofBinaryTree r)

/-- The trees in which data are written are Mathlib's binary trees without labels. -/
def Tree.equivBinaryTree : Tree ≃ BinaryTree Unit where
  toFun := toBinaryTree
  invFun := ofBinaryTree
  left_inv t := by
    induction t with
    | nil => rfl
    | node l r hl hr => exact congrArg₂ Tree.node hl hr
  right_inv t := by
    induction t with
    | nil => rfl
    | node _ l r hl hr => exact congrArg₂ (BinaryTree.node ()) hl hr

end Complexity
