import EarlyWarning.Definitions.Decoding

/-!
# Decoders that merge lists (Definition 7.1)

In the paper one leaf is singled out, and its target makes the targets of all the leaves sum to the syndrome. Here the
children of each node are ordered so that this is the leftmost leaf. An inner node fixes, without reading the syndrome, the
sum of the targets in its right subtree, and the rest of its own target goes to its left subtree.
-/

noncomputable section
namespace EarlyWarning
open Matrix

/-- A full binary tree for merging lists of vectors from `V`. -/
inductive MergeTree (V : Type)
  /-- A leaf has a base list. -/
  | leaf (base : List V)
  /-- An inner node keeps the sum of `a` from the left list `L` and `b` from the right list `R` if `keep L R a b`. -/
  | node (left right : MergeTree V) (rightTarget : Syndrome) (keep : List V → List V → V → V → Bool)

namespace MergeTree

variable {V : Type} [Add V] (extend : Syndrome → V → V)

/-- The largest number of edges between the root and a leaf. -/
def depth : MergeTree V → ℕ
  | leaf _ => 0
  | node left right _ _ => max left.depth right.depth + 1

/-- The list of the root, when the targets sum to `y`, and a leaf with the target `z` extends its vectors by `extend z`. -/
def list : MergeTree V → Syndrome → List V
  | leaf base, y => base.map (extend y)
  | node left right z keep, y =>
    let L := left.list (y - z)
    let R := right.list z
    L.flatMap fun a => (R.filter (keep L R a)).map (a + ·)

/-- The total length of all the lists. -/
def totalLength : MergeTree V → Syndrome → ℕ
  | leaf base, _ => base.length
  | node left right z keep, y => ((node left right z keep).list extend y).length + left.totalLength (y - z) + right.totalLength z

end MergeTree

/-- The choices that a merge-tree decoder makes for one iteration, from the matrix `H` and its coins. -/
structure MergeChoices (H : ParityCheck) where
  /-- It may append columns to `H`. -/
  extra : ℕ
  appended : Matrix Row (Fin extra) 𝔽
  /-- It chooses `r` linearly independent columns. The other positions form its information set. -/
  chosen : Row ↪ Position ⊕ Fin extra
  independent : IsUnit ((fromCols H appended).submatrix id chosen)
  /-- Its tree has at least two leaves. -/
  tree : MergeTree (Position ⊕ Fin extra → 𝔽)
  two_leaves : 1 ≤ tree.depth

/-- The vector with the syndrome `y` that agrees with `u` on the information set. -/
def MergeChoices.extend {H : ParityCheck} (m : MergeChoices H) (y : Syndrome) (u : Position ⊕ Fin m.extra → 𝔽) :
    Position ⊕ Fin m.extra → 𝔽 :=
  u + solveOn (fromCols H m.appended) m.chosen (y - fromCols H m.appended *ᵥ u)

/-- **Definition 7.1.** On the matrix `H` and `v` errors, `A` is a merge-tree decoder of depth at most `d` and size at most `T`. As at the
end of Section 7, it may make several iterations, whose choices do not depend on the syndrome. It succeeds only if the error vector,
with zeros appended, is in the list of a root. Its size is the expected total length of all the lists. Linear algebra is free. -/
def MergesLists {Coins : Type} (coins : Law Coins) (A : Decoder Coins) (H : ParityCheck) (v d : ℕ) (T : ℝ) : Prop :=
  ∃ iterations : Coins → List (MergeChoices H),
    (∀ c e, A (H, H *ᵥ e, c) = some e → ∃ m ∈ iterations c, Sum.elim e 0 ∈ m.tree.list m.extend (H *ᵥ e)) ∧
    (∀ c, ∀ m ∈ iterations c, m.tree.depth ≤ d) ∧
    (coins.ex fun c => (χ v).ex fun e => ((iterations c).map fun m => (m.tree.totalLength m.extend (H *ᵥ e) : ℝ)).sum) ≤ T

/-- `A` is a merge-tree decoder of depth at most `d` and size at most `T`, for every code and up to the full number of errors. -/
def IsMergeTreeDecoder {Coins : Type} (coins : Law Coins) (A : Decoder Coins) (d : ℕ) (T : ℝ) : Prop :=
  ∀ X, ∀ v ≤ t, MergesLists coins A (parityCheck X) v d T

/-- `μ_v`, the distribution of the first `n - r = k - 24` entries of a sample of `χ_v`. -/
def firstEntries (v : ℕ) : Law (Fin (k - 24) → 𝔽) := (χ v).map fun e i => e (.inl (i.castLE (Nat.sub_le k 24)))

end EarlyWarning
