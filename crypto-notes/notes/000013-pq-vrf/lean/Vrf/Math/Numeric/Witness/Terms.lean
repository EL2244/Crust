import Vrf.Math.Numeric.Witness
/-! Each kind of term between two close bounds, and a table read as a chance. -/
namespace Vrf.Numeric
open Real Finset

/-- Logarithms, roots, real powers, sums, products and tails, each to three digits. -/
theorem terms : (0.693 < log 2 ∧ log 2 < 0.694) ∧ (1.414 < √2 ∧ √2 < 1.415) ∧ (1.259 < (2 : ℝ) ^ (1 / 3 : ℝ) ∧ (2 : ℝ) ^ (1 / 3 : ℝ) < 1.26) ∧
    (2.928 < ∑ i ∈ range 10, 1 / (i + 1 : ℝ) ∧ ∑ i ∈ range 10, 1 / (i + 1 : ℝ) < 2.929) ∧
    (0.288 < ∏ i ∈ range 20, (1 - 1 / 2 ^ (i + 1) : ℝ) ∧ ∏ i ∈ range 20, (1 - 1 / 2 ^ (i + 1) : ℝ) < 0.289) ∧
    (0.753 < ∑' k : ℕ, rexp (-(1 / 2 * (1 + k) ^ 2)) ∧ ∑' k : ℕ, rexp (-(1 / 2 * (1 + k) ^ 2)) < 0.754) := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ < tail (1 / 2) 1 ∧ tail (1 / 2) 1 < _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> exact lt 30 (by decide +kernel)
/-- At deviation 1 the chance of |y| ≥ 1 is 0.60…, and that of |y| ≥ 2 is 0.11…. -/
theorem table : ⌊100 * ((Common.gauss 1).toOuterMeasure {y | 1 ≤ |y|}).toReal⌋₊ = 60 ∧
    ⌊100 * ((Common.gauss 1).toOuterMeasure {y | 2 ≤ |y|}).toReal⌋₊ = 11 := by
  have h := of_tails controls.2.2.1 (ν := 1) (by norm_num)
  simp only [sqrt_one] at h
  exact ⟨by simpa using h 0, by simpa using h 1⟩
end Vrf.Numeric
