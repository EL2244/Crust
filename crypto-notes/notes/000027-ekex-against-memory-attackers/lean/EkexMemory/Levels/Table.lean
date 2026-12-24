import EkexMemory.Numbers.Rounding
import EKEX.DirectProduct.Table
import EKEX.DirectProduct.Tails

/-! # The two computations behind the security levels of machines -/

namespace EkexMemory
open EKEX

/-! ## Quantum machines

Eve's queries are measured at 161 strengths. Near strength number 118, which matches her 2¹¹⁸ queries, what counts is her chance of guessing.
At the other strengths it is her gates. -/

/-- The cost `κ` of a replacement, for a simulated machine of 2¹²⁸ steps. -/
def κmax : ℚ := 0.000863 / 2 ^ 17

def slope (i₀ : ℕ) : ℕ → ℚ
  | 0 => max (κmax / 2) (root (64 / (1 + i₀)))
  | n + 1 => max (κmax / 2) (root (κmax * slope i₀ n / 2 + 0.0004 * (282 * (282 + i₀) / (2 * 282 + i₀)) * slope i₀ n ^ 2))

/-- A bound on the last slope. -/
def lastSlope (i₀ : ℕ) : ℚ := κmax * if i₀ ≤ 32 then 0.565 else 0.62

theorem slope_le : ∀ e < 8, slope (8 * 2 ^ e) 19 ≤ lastSlope (8 * 2 ^ e) := by decide +kernel

/-- For each strength, the number of runs that are replaced, and the offset of the tangents. -/
def replaced (i : ℕ) : ℕ := min 282 (296 - (118 - i) - (i - 118))
@[inherit_doc replaced] def offset (i : ℕ) : ℕ := 8 * 2 ^ (7 - (118 - i + (i - 118)) / 3)

/-- The detection probabilities of all strings together, for 2¹¹⁸ queries. -/
def detections (i : ℕ) : ℚ := 18.6 * min (1.16 * (2 ^ 118) ^ 3 / 2 ^ i : ℚ) (2 ^ 118 * 2 ^ i / 1.16)

/-- The chance of guessing the hidden bits of an accepted batch. -/
def guessChance : ℚ := 1.5 / (2 ^ 276 : ℕ)

def atStrength (i : ℕ) : ℚ :=
  up (2 ^ 32 * (detections i * ((replaced i + offset i) / offset i) ^ 2 * (guessChance + 0.5004 ^ replaced i) +
    lastSlope (offset i) ^ 2 * (replaced i * (replaced i + offset i))))

theorem sum_atStrength : ∑ i ∈ Finset.range 161, 0.708 / (2 - 1 / 2 ^ i) * atStrength i ≤ 0.604 * 0.985 := by decide +kernel

/-! ## Classical machines -/

/-- Bounds on the root of the probability that Alice's polynomials are nearly full, with `c` fixed views. -/
def near (c : ℕ) : ℚ := [0.0442, 0.0513, 0.0591, 0.0678, 0.0775, 0.0881, 0.0997, 0.1124, 0.1261, 0.1408, 0.1566, 0.1733].getD c 0.71

theorem near_spec : ∀ c < 12, 0 ≤ near c ∧ (1 - Tails.below 398 500000 (226 - c)) / 2 ≤ near c ^ 2 := by decide +kernel

def rates : Table.Rates := ⟨227, 86, 335, near, 0.00102, 1.71 / 2 ^ 20, 2 ^ 122, 2 ^ 10, 280, 128⟩

def gaps : List ℕ := [32, 17, 9, 3, 2, 1, 1, 1, 1] ++ List.replicate 11 2

/-- The table bounds the chance of a right guess by 0.75 λ / 2³² with 255 hidden runs, and by 0.55 λ / 2³² with 280. -/
theorem potentials_le : (rates.potentials gaps 0).getD 255 0 * 10000 ≤ 7425 * 38 * 2 ^ 28 ∧
    (rates.potentials gaps 0).getD 280 0 * 10000 ≤ 5445 * 63 * 2 ^ 28 := by decide +kernel

end EkexMemory
