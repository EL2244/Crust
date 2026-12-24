import MinRankToLPN.Definitions.Merger

/-! # The central step, which needs no hardness assumption -/

namespace MinRankToLPN

/-- **The number of products left behind is only polynomial in `g`** (Section 4.3, and our form of Proposition 11.1). On `D` positions,
take pads with `D ^ (1 / b)` cells in a slice, whose noise has a tiny power of `D` products of `g` factors. All these products merge into
`G²`, where `G` is the number of generations, and only `O(D ^ (1 / b))` entries of cross terms become unknowns. (So the statement has
content from `b = 2` on.) The tiny power is `e / (a * g * b)`. Our bound on `a` is cruder than the paper's, but its logarithm is polynomial,
which is what garbling needs. -/
def ProductsMerge : Prop :=
  ∀ g ≥ 2, ∀ b ≥ 1, ∀ e ≥ 1,
    let G := 2 ^ 13 * b ^ 2 * g
    ∃ a, e ≤ a ∧ a ≤ e * 2 ^ (9 * G ^ 2) ∧ CanMerge g e a (g * b) (G ^ 2)

end MinRankToLPN
