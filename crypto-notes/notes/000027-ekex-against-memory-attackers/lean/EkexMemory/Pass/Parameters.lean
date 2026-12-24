import EkexMemory.Fingerprint.Solver

/-! # The parameters of a tolerant pass -/

noncomputable section
namespace EkexMemory
open EKEX

/-- The pass looks for `S` images, with `r` tries and a check of length `A` for each. It needs `S₀` of them, of which `E₀` may be at ambiguous
coordinates, and it tolerates `E₁` wrong ones. It works for the codes in which a share of at most `x` of the coordinates is ambiguous, and
then fails with probability `1 / m²`. It contradicts the assumption if a distinguisher of size `T` has a gap of `T / size`. -/
structure Pass : Type where
  (rows S S₀ r A E₀ E₁ m : ℕ)
  x : ℚ
  size : ℕ
  chain : List Step

namespace Pass
variable (π : Pass) (p N H P u : ℕ)

/-- Each of the four ways to fail has probability at most `1 / K`. -/
def K : ℕ := 4 * π.m ^ 2 + 1

/-- The probabilities that the search for an unambiguous coordinate gives a wrong image, and that it does not give the right one. -/
def wrong : ℚ := (1 - 0.40001 ^ π.r) * (3 / 7 ^ π.A)
@[inherit_doc wrong] def miss : ℚ := 0.40001 ^ π.r + π.wrong

def gates (c : ℕ) : ℚ := π.S * (π.r * ((2.2 * root c + 14.01 + 1.01 * π.A) * (4.005 * π.size))) + (2 ^ 140 : ℕ)

def InRange : Prop :=
  (1000 ≤ N ∧ N ≤ 2 ^ 14 ∧ 305 ≤ H ∧ 2 * H ≤ N ∧ P ≤ 2000 ∧ 32 ≤ π.rows ∧ π.rows ≤ N - u ∧ N ≤ N - u + 256) ∧
    (π.S₀ ≤ π.S ∧ π.S ≤ N - u ∧ π.E₀ + 2 ≤ π.S₀ ∧ 1 ≤ π.E₁ ∧ 2 * π.E₁ ≤ N) ∧ 1 ≤ π.A ∧ π.A ≤ 100 ∧ 0 < π.size ∧ π.size ≤ 2 ^ 397

instance : Decidable (π.InRange N H P u) := @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

/-- The paper's conditions on tolerant parameters, for codes of length `N` and dimension `H` with `u` marked coordinates, a budget of `2 ^ P`
gates, and a share `β` of codes on which a given pair of coordinates cannot be told apart. -/
def passes (β : ℚ) : Bool :=
  decide (π.InRange N H P u) &&
  decide (0 < π.x ∧ β < 1 ∧ 0 ≤ π.wrong ∧ 4 / (π.K : ℚ) + 1 / (2 ^ 200 : ℕ) ≤ (1 / π.m) ^ 2 ∧ π.gates (N - u) ≤ (2 ^ 900 : ℕ)) &&
  -- the minimum distance, the dual distance, and the distance on a sample
  tailFits N π.rows (1 / p) (2 * p ^ (H + 1) * 2 ^ 20 : ℕ) &&
  tailFits N (N - 2 * π.E₁) (1 / p) (2 * p ^ (N - H + 1) * 2 ^ 20 : ℕ) &&
  tailFits (u + π.S₀) (u + π.S₀ - (π.E₀ + 2)) (1 / p) (2 * p ^ (H + 1) * (2 ^ 20 * π.K) : ℕ) &&
  -- too few images, too many ambiguous coordinates, too many wrong images
  tailFits π.S (π.S + 1 - π.S₀) π.miss π.K &&
  tailFits π.S₀ (π.E₀ + 1) π.x π.K &&
  tailFits π.S (π.E₁ + 1) (π.x + π.wrong) π.K

/-- The same conditions, and those on the chain. -/
def fits (β : ℚ) : Bool := π.passes p N H P u β &&
  climbs N π.rows ((2 ^ P : ℕ) - 2 * largeCost) π.chain (N - u) ⟨0, π.gates (N - u) + 2 * largeCost, 1 / π.m⟩ ((N - u : ℕ) * β / π.x + 0.00002)

end Pass
end EkexMemory
