import PolynomialFactoring.Rank.Standing
import PolynomialFactoring.Group.VectorSpace
import PolynomialFactoring.Linear.Contradiction

/-!
# The algorithm is never stuck

A stuck coloring of width `C log log n` would hide a vector space, and no vector space can hide.
-/

namespace PolynomialFactoring

/-- No stuck coloring survives the fixing of `12 log log n + O(1)` short tuples. -/
theorem Coloring.depth_lt {Ω : Type} [Fintype Ω] (M : Coloring Ω) : M.depth < 12 * rounds Ω := by
  have := ten_le_rounds (Ω := Ω)
  by_contra! deep
  obtain ⟨a, generic⟩ := M.exists_generic_point
  -- The classes cannot go on squaring, so there is a vector space,
  obtain ⟨N, -, depth, ℓ, _, V, _, _, _, _, hides⟩ := M.exists_vectorSpace (by omega) generic
  -- and in it a density would square.
  have := N.depth_le_of_hides V ℓ
  omega

/-- **The combinatorial theorem.** -/
theorem never_stuck : NeverStuck := neverStuck_of_depth_lt 12 fun _ _ M => M.depth_lt

end PolynomialFactoring
