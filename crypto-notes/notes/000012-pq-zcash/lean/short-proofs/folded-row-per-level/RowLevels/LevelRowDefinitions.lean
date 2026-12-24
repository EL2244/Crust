import FoldTower.TowerDefinitions
import LayoutProtocol.ProtocolDefs
/-! The levels of the certificate: Q = 2^64, q = 2^192; t points, g ground bits. -/
namespace FoldedRowStep
open FoldTowerTests ClaimLayer
structure HRow where
  (n μ H N As j t g : ℕ)
structure LRow where
  (n μ k₀ As r ℓ w t g : ℕ)

/-- The hypotheses of folded_step_sound at ε = 7/2^136, |F°| = 2^191; 168 bits at χ, 132 at (ζ, Z) and at the points,
with the factor (1 + n/2^64)^t of a single tree at every level. -/
def HRow.Holds (x : HRow) : Prop :=
  (x.μ * x.H + 3 * x.μ + 3 ≤ x.N ∧ x.N ≤ x.As ∧ x.As ≤ x.n ∧ x.μ * x.H + 2 * x.j ≤ x.As ∧
    x.n.choose 4 * 2 ^ 192 ≤ (x.j + 1).choose 4 * (2 ^ 64) ^ 4 ∧ x.n * x.N < (x.As - x.j) ^ 2 ∧
    x.μ = 2 ^ x.μ.log2 ∧ x.n ≤ 2 ^ 32) ∧
  ((x.N + 9 * x.μ + 12 : ℕ) / 2 ^ 191 : ℝ) ^ 5 * ((2 ^ 192 * JJ x.n (x.N + 1) (x.As - x.j)) ^ 2 +
    JJ x.n x.N x.As ^ 4 / (7 / 2 ^ 136) ^ 5) ≤ 1 / 2 ^ 168 ∧
  (2 * (7 / 2 ^ 136) + (x.N / x.μ + 23 : ℕ) / 2 ^ 191 : ℝ) ≤ 1 / 2 ^ 132 ∧
  (1 + x.n / 2 ^ 64 : ℝ) ^ x.t * eps7 x.n x.As x.t / 2 ^ x.g ≤ 1 / 2 ^ 132

/-- The hypotheses and errors of ClaimLayer.fold_weights_extract (random-modulus-rows) at ε = 2^(-132)/3: 132 bits in each round,
with the same factor at the points. -/
def LRow.Holds (x : LRow) : Prop :=
  let d := x.μ * x.k₀ - 1 + 3 * x.μ
  d + x.r < x.As ∧
  epsLong (2 ^ 64) x.n d x.As x.r (1 / (3 * 2 ^ 132)) (((d + 3 * x.μ + 2 * x.r + x.w : ℕ) / 2 ^ 192) ^ x.ℓ) ≤ 1 / 2 ^ 132 ∧
  bb x.n d x.As (x.r + 1) / (2 ^ 64) ^ (x.r + 1) + 1 / (3 * 2 ^ 132) +
    (x.k₀ + 2 * x.r + 2 * (3 * x.μ) : ℕ) / (2 ^ 192 - 2 ^ 128) ≤ 1 / 2 ^ 132 ∧
  (1 + x.n / 2 ^ 64 : ℝ) ^ x.t * eps7 x.n x.As x.t / 2 ^ x.g ≤ 1 / 2 ^ 132

def rowsH : List HRow := [
  ⟨458752, 512, 31, 17920, 91459, 8, 49, 18⟩,
  ⟨1179648, 512, 29, 16896, 142034, 19, 37, 19⟩,
  ⟨1179648, 512, 30, 17408, 144720, 19, 37, 20⟩,
  ⟨458752, 256, 64, 17408, 90174, 8, 49, 17⟩,
  ⟨221184, 16, 34, 595, 11551, 5, 27, 17⟩,
  ⟨1048576, 256, 64, 17408, 135942, 17, 38, 20⟩,
  ⟨245760, 16, 34, 595, 12410, 5, 26, 20⟩,
  ⟨1245184, 256, 78, 20992, 315105, 20, 57, 19⟩,
  ⟨458752, 16, 41, 707, 51938, 8, 35, 22⟩,
  ⟨1441792, 512, 39, 22016, 346832, 23, 54, 21⟩,
  ⟨458752, 16, 43, 739, 53094, 8, 36, 20⟩,
  ⟨483328, 1024, 240, 249856, 347841, 8, 236, 20⟩,
  ⟨303104, 32, 122, 4003, 35153, 6, 37, 17⟩,
  ⟨262144, 256, 80, 21504, 75445, 5, 64, 17⟩,
  ⟨40960, 16, 42, 723, 5488, 4, 40, 16⟩,
  ⟨460800, 1024, 160, 167936, 327344, 8, 225, 21⟩,
  ⟨221184, 64, 41, 2819, 50545, 5, 54, 17⟩,
  ⟨210944, 512, 40, 22528, 97290, 4, 103, 17⟩,
  ⟨56320, 32, 22, 803, 13221, 4, 55, 17⟩,
  ⟨409600, 256, 61, 16896, 84336, 7, 50, 18⟩,
  ⟨344064, 128, 60, 8192, 53300, 6, 42, 19⟩,
  ⟨1179648, 256, 52, 14336, 130936, 19, 35, 21⟩]

def rowsL : List LRow := [
  ⟨131072, 8, 35, 488, 51, 37, 64, 14, 19⟩,
  ⟨147456, 8, 33, 357, 55, 40, 64, 13, 19⟩,
  ⟨34816, 8, 33, 334, 43, 32, 64, 17, 18⟩,
  ⟨81920, 16, 16, 404, 50, 36, 32, 15, 17⟩,
  ⟨122880, 8, 28, 298, 48, 35, 64, 13, 19⟩]
end FoldedRowStep
