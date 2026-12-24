import RankBarrier.FrontPage
import RankBarrier.Introduction
import RankBarrier.Sanity

/-!
# A barrier for rank methods against arithmetic circuits

What is proved is in `RankBarrier.Statements`. Every barrier is proved in two halves.

1. **Linear matrices, a fixed fraction of the rank.** A product does not remember which factor came first, so a matrix of
   low rank on products can be compressed to zero (`Tools.TwoOrders`). Hence one product has nearly the maximal rank, and a
   recursion on the degree makes its factors easy (`Programs`, `Circuits`, `Restricted`).
2. **Any degree, nearly all of the rank.** A longer sum of easy polynomials does it (`Amplification`).
-/
