import ConstantNoise.Failure.Numbers.None
import ConstantNoise.Failure.Numbers.One
import ConstantNoise.Failure.Numbers.Three
import ConstantNoise.Failure.Numbers.Two

/-!
# The four sums together

There is one sum for each number of leading blocks. The kernel evaluates each in a file of its own.
-/

noncomputable section
namespace ConstantNoise.Failure

def certificate : (extra : ℕ) → Certificate
  | 0 => threeLeading
  | 1 => twoLeading
  | 2 => oneLeading
  | _ + 3 => noneLeading

theorem certificate_complete (extra : ℕ) (le : extra ≤ 3) : (certificate extra).complete extra = true := by
  interval_cases extra <;> rw [certificate]
  exacts [threeLeading_complete, twoLeading_complete, oneLeading_complete, noneLeading_complete]

/-- Ω₀ + Ω₁ + Ω₂ + Ω₃ -/
theorem sum_of_bounds : ∑ extra ∈ Finset.range 4, value ((certificate extra).bound extra) ≤ 4.8 / 2 ^ 120 := by
  have terms (f : Certificate → ℕ → ℝ) : ∑ extra ∈ Finset.range 4, f (certificate extra) extra =
      f threeLeading 0 + f twoLeading 1 + f oneLeading 2 + f noneLeading 3 := by
    simp [Finset.sum_range_succ, certificate]
  rw [terms fun C extra => value (C.bound extra)]
  exact (add_le_add (add_le_add (add_le_add threeLeading_bound twoLeading_bound) oneLeading_bound) noneLeading_bound).trans
    (by norm_num)

end ConstantNoise.Failure
