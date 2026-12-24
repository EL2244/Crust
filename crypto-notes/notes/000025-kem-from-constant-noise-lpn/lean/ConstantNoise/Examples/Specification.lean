import ConstantNoise.Compression.ParsedTree
import ConstantNoise.Definitions.Scheme
import ConstantNoise.Failure.Choices

/-!
# Checks on the specification

Two definitions stop at a fixed number: the parser of the tree at depth 14, and the search for a class at 32. Neither limit
cuts anything off.
-/

namespace ConstantNoise.Examples

/-- The nodes in preorder, as in the file. -/
def nodes : {d : ℕ} → Tree d → List ℕ
  | _, .plain => [1]
  | _, .coded μ => [2 + μ]
  | _, .inner left right => 0 :: (nodes left ++ nodes right)

theorem nodes_beq : (nodes parsedTree).beq treeFile = true := by decide +kernel

/-- The tree is the whole file. -/
theorem tree_is_the_file : nodes tree = treeFile :=
  have same (a b : List ℕ) (h : a.beq b = true) : a = b := eq_of_beq h
  (congrArg nodes tree_eq).trans (same _ _ nodes_beq)

/-- It has 2892 inner nodes and 729 plain leaves among its 5785 nodes. -/
theorem tree_counts : (nodes tree).length = 5785 ∧ (nodes tree).count 0 = 2892 ∧ (nodes tree).count 1 = 729 := by
  rw [tree_eq]
  decide +kernel

/-- The class of a finite rank is the least c with t ≤ t_c. -/
theorem classOf_isLeast {t : ℕ} (finite : t ≤ 2 ^ 16) : IsLeast {c | t ≤ classEnd c} (classOf t) := by
  have ends : ∀ c < 32, classOf (classEnd c) = c ∧ classOf (classEnd c + 1) = c + 1 := by decide +kernel
  have small := Failure.classOf_finite finite
  refine ⟨Nat.le_of_lt_succ (Failure.classOf_mono.reflect_lt (by rw [(ends _ small).2]; omega)), fun c le => ?_⟩
  by_cases low : c < 32
  exacts [(Failure.classOf_mono le).trans (ends c low).1.le, by omega]

theorem label_is_ascii : label = word (Nat.ofDigits 256 ("constLPN".toList.map Char.toNat)) := congrArg word (by decide)

end ConstantNoise.Examples
