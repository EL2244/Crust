import Froberg.PolynomialSystems
import Froberg.Examples.Coefficients
import Froberg.Examples.FiveCubes
import Froberg.Examples.OneQuadric
/-!
# The examples

Two examples put numbers into the theorems. The other two mark their limits: Theorem 1.2 fails for matrices of
size one, and Theorem 1.3 fails for a single quadric.
-/
namespace Froberg
open PowerSeries (coeff)
open Examples (alternatingCount)
universe u

/-- The example of the introduction: 8568 - 11200 + 2660 = 28 dimensions are left. -/
theorem twenty_quadrics : TwentyQuadrics.{u} := by
  have counts : (∀ e ≤ 5, 0 < alternatingCount 14 20 2 e) ∧ alternatingCount 14 20 2 5 = 28 := by
    have values := Examples.count_twenty_quadrics
    simp only [List.range, List.range.loop, List.map, List.cons.injEq] at values
    exact ⟨fun e he => by interval_cases e <;> omega, by omega⟩
  have predicted : coeff 5 (truncation (regularSeries 14 fun _ : Fin 20 => 2)) = 28 := by
    rw [coeff_truncation_of_pos fun e he => by rw [Examples.coeff_regularSeries]; exact_mod_cast counts.1 e he,
      Examples.coeff_regularSeries]
    exact_mod_cast counts.2
  exact ⟨predicted, fun F _ f hf => predicted.ge.trans (froberg_bound F 14 20 _ f (fun _ => one_le_two) hf 5)⟩

/-- The example after Corollary 4.1. -/
theorem two_hundred_equations : TwoHundredEquations.{u} := by
  obtain ⟨positive, nonpositive⟩ := Examples.count_two_hundred_quadrics
  have predicted : firstNonpositive (regularSeries 100 fun _ : Fin 200 => 2) = 14 := by
    refine firstNonpositive_eq (e := 14) (fun e he => ?_) ?_ <;> rw [Examples.coeff_regularSeries]
    exacts [Int.cast_pos.2 (positive e he), Int.cast_nonpos.2 nonpositive]
  refine ⟨predicted, fun F _ g quadratic => ?_⟩
  simpa only [quadratic, predicted] using regularity_bound F 100 200 g fun i => by simp [quadratic]

/-- The example after Theorem 1.2. -/
theorem five_cubes : FiveCubes :=
  ⟨coeff_truncation_of_nonpos le_rfl (by rw [Examples.coeff_regularSeries, Examples.count_five_cubics, Int.cast_zero]),
    Examples.five_cubes_leave_something⟩

/-- **Example 7.4**, in degree 10. -/
theorem one_quadric : OneQuadric.{u} := by
  obtain ⟨positive, value⟩ := Examples.count_one_quadric
  refine ⟨?_, fun F _ _ => ?_⟩
  · rw [coeff_truncation_of_pos fun e he => by rw [Examples.coeff_booleanSeries]; exact_mod_cast positive e he,
      Examples.coeff_booleanSeries]
    exact_mod_cast value
  · rw [Examples.mk_eq_sumOfPairs]
    exact ⟨Examples.sumOfPairs_mem F, (Examples.one_quadric_le F).antisymm (Examples.one_quadric_ge F)⟩

end Froberg
