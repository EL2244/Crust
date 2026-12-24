import TriangleKeys.FourCliques.Costs

/-!
# Cliques of four vertices (Section 10)

The cross terms cost no more than writing down the `n ^ 3` entries of the table of triangles, and neither does one run
of a party for each triple of blocks. So any hardness above `n ^ 3` gives a gap.
-/

namespace TriangleKeys

/-- **Theorem 10.1.** -/
theorem four_cliques : FourCliques := by
  refine ⟨Four.pattern, Four.layout, fun m => ?_⟩
  have exponents := Four.hasExponents m
  rw [show (1.95 / 1.06 : ℝ) = 195 / 106 by norm_num] at exponents
  exact ⟨exponents.works, fun sizes τ above hard E below => exponents.withstands_of_cliques Four.isComplete Four.room hard
    (above.trans_le' (by norm_num)) (by grind)⟩

end TriangleKeys
