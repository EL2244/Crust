import Mathlib

/-!
# The sizes of one encoding (Section 7.3)

The windows lie in a box of side `M` and dimension `d = M z`, and a kept row has `z` extreme digits. The rows of cells,
and likewise their columns, are the points of a box of side `Q` and dimension `D`.
-/

noncomputable section
namespace OilAndVinegar.Mosaic

/-- The side `μ` of the grid: `Q ^ D` cells, each with one row of tiles for every set of `z` coordinates. -/
def gridSide (M Q D z : ℕ) : ℕ := Q ^ D * (M * z).choose z

/-- The number `k` of colors. A color is a grade, with the places and values of the extreme digits of a row and a
column. -/
def colorCount (M Q D z : ℕ) : ℕ := (D * Q ^ 2 + 1) * ((M * z).choose z * 2 ^ z) ^ 2

/-- The number `P` of blocks along the side of a tile: one for each way to fill in the digits that are not extreme. -/
def tileBlocks (M z : ℕ) : ℕ := (M - 1) ^ ((M - 1) * z)

/-- The relative rank of the noise is this number times `6 s / t + 1`. The first two factors are lost in sharing rank
between cells and the third in discarding rows. The last is the fraction of the box that is low or high. -/
def rankLoss (M Q D z : ℕ) : ℝ := (D * Q ^ 2 + 1) * 2 ^ D * (M * z + 1) * (2 * Real.exp (-z / (32 * M)))

end OilAndVinegar.Mosaic
