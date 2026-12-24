import TriangleKeys.Appendix.Table
import TriangleKeys.Statements

/-!
# Matrix products with three unequal sides (Appendix A)

This is the method of Coppersmith and Winograd, applied to the square of their tensor.

1. The tensor has border rank `q + 2` (`Winograd`), so a high power of its square has small rank (`BorderRank`).
2. The square is graded into components, and these into parts that are matrix products (`Square`).
3. Setting variables to zero turns a product of graded tensors into a direct sum of many products of components. This is
   Lemma A.2 (`Laser`), which hashes (`Hashing`) into a set without progressions (`Behrend`).
4. Two such steps leave a direct sum of many large matrix products (`TwoSteps`). By Lemma A.1 (`SumInequality`), its rank
   can be small only if `ω(a, b, c)` is.
5. For the paper's distributions (`Distributions`) this gives Proposition A.3, whose formula (`Formula`) the kernel
   evaluates ten times (`Table`).
-/

namespace TriangleKeys
open Appendix

/-- **Table 1.** -/
theorem rectangular_products : RectangularProducts :=
  ⟨bound_1, bound_2, bound_3, bound_4, bound_5, bound_6, bound_7, bound_8, bound_9, bound_10⟩

end TriangleKeys
