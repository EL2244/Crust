import RandomWiring.Definitions.RandomMatrix
import RandomWiring.Words

/-! # Inversion has different moves for different key words

Apart from four exceptional points, the moves for two key words agree only at the roots of a quadratic equation. -/

namespace RandomWiring.RandomMatrix

variable {F : Type} [Words F]

/-- **Inversion satisfies (17.1).** Two moves agree in at most six points, and there are at least eight words. -/
theorem inversion_movesDiffer (three_le : 3 ≤ width F) : MovesDiffer (Equiv.inv F) := by
  intro ζ ζ' e ne nonzero same
  have avoid (points : List F) (few : points.length < 8) : ∃ x, x ∉ points := by
    have eight : 2 ^ 3 ≤ Fintype.card F := card_word (F := F) ▸ Nat.pow_le_pow_right Nat.two_pos three_le
    simpa using Finset.exists_mem_notMem_of_card_lt_card (points.toFinset_card_le.trans_lt (few.trans_le eight))
  have fraction (κ x : F) (pole : x ≠ -κ) (zero : x ≠ -e⁻¹ - κ) : ((x + κ)⁻¹ + e)⁻¹ * (1 + e * (x + κ)) = x + κ := by
    grind only
  have quadratic (x : F) (regular : x ∉ [-ζ, -e⁻¹ - ζ, -ζ', -e⁻¹ - ζ']) :
      (1 + e * (x + ζ)) * (1 + e * (x + ζ')) + 1 = 0 := by
    simp only [List.mem_cons, not_or] at regular
    have agree : ((x + ζ)⁻¹ + e)⁻¹ + ζ = ((x + ζ')⁻¹ + e)⁻¹ + ζ' := congrFun same x
    have first := fraction ζ x regular.1 regular.2.1
    have second := fraction ζ' x regular.2.2.1 regular.2.2.2.1
    generalize ((x + ζ)⁻¹ + e)⁻¹ = p, ((x + ζ')⁻¹ + e)⁻¹ = q at agree first second
    refine mul_left_cancel₀ (sub_ne_zero.2 ne) ?_
    linear_combination (1 + e * (x + ζ)) * (1 + e * (x + ζ')) * agree - (1 + e * (x + ζ')) * first +
      (1 + e * (x + ζ)) * second
  obtain ⟨x, regular⟩ := avoid [-ζ, -e⁻¹ - ζ, -ζ', -e⁻¹ - ζ'] (by simp)
  obtain ⟨y, other⟩ := avoid (x :: -(x + ζ + ζ') :: [-ζ, -e⁻¹ - ζ, -ζ', -e⁻¹ - ζ']) (by simp)
  rw [List.mem_cons, List.mem_cons, not_or, not_or] at other
  refine mul_ne_zero (pow_ne_zero 2 nonzero) (mul_ne_zero (sub_ne_zero.2 other.1) (sub_ne_zero.2 other.2.1)) ?_
  linear_combination quadratic y other.2.2 - quadratic x regular - e * (y - x) * CharTwo.two_eq_zero (R := F)

end RandomWiring.RandomMatrix
