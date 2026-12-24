import TriangleKeys.Appendix
import TriangleKeys.Triangles.Costs

/-! # Unequal blocks (Section 9.3) -/

namespace TriangleKeys

/-- The third class is a single block. -/
def unequalBlocks : BlockSizes := ⟨![0.79, 0.81, 1], fun p => by fin_cases p <;> norm_num, fun p => by fin_cases p <;> norm_num⟩

theorem unequalBlocks_hasExponents (m : Model) : HasExponents m unequalBlocks.layout 0.4 1.8322 2.2323 := by
  obtain ⟨-, -, nearlySquare, long, flat, -⟩ := rectangular_products
  have shorter : bilinearExponent 1 1 0.79 ≤ bilinearExponent 1 1 0.81 := by apply bilinearExponent_mono <;> norm_num
  have sizes : (unequalBlocks.a 0 : ℝ) = 0.79 ∧ (unequalBlocks.a 1 : ℝ) = 0.81 ∧ (unequalBlocks.a 2 : ℝ) = 1 := by
    simp [unequalBlocks]
  have sides : (0.79 / 2 : ℝ) = 0.395 ∧ (2 - 0.81 : ℝ) = 1.19 ∧ (2 - 1 : ℝ) = 1 := by norm_num
  apply unequalBlocks.hasExponents <;> try simp only [sizes, sides]
  case flat => apply Multiplies.of_bilinear <;> linarith [bilinearExponent_swap 1 0.81 0.395]
  case first => apply Multiplies.of_bilinear <;> linarith [bilinearExponent_swap 1.19 0.81 0.79]
  case second => apply Multiplies.of_bilinear <;> linarith [bilinearExponent_swap 1 1 0.81]
  case third => apply Multiplies.of_bilinear <;> linarith
  all_goals norm_num

theorem unequal_blocks : UnequalBlocks := ⟨triangle, unequalBlocks.layout, fun m =>
  have exponents := unequalBlocks_hasExponents m
  ⟨exponents.works, fun sizes τ above hard E below => exponents.withstands_of_cliques triangle_isComplete unequalBlocks.room hard
    (by simp only [max_lt_iff]; and_intros <;> linarith) (by rw [lt_div_iff₀ (by norm_num)] at below; linarith)⟩⟩

end TriangleKeys
