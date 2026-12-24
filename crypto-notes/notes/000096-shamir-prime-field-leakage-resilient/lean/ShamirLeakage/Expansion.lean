import ShamirLeakage.Expansion.FromInverse
import ShamirLeakage.Inverse

/-!
# The expansion (Theorem 13.2)

The proof is by induction on the degree. At most `k` shares are independent. The expansion for some parties gives the
inverse statement for `k / 8` more, and that gives the expansion for them. Each round multiplies `C` by a constant,
which is where the condition `C 2 ^ O(d) ≤ log k` comes from.
-/

namespace ShamirLeakage

open Finset Polynomial Expansion

/-- With at most `k` parties there is only the main term. -/
theorem expansion_zero (C : ℝ) (k : ℕ) : ExpansionHolds 0 C k := by
  intro p _ I config ψ _ 𝓡 _ lists
  have same (R R' : Relation I 0 k) : R.Equivalent R' := Relation.equivalent_iff.2 fun z _ _ _ => by
    rw [(R.isPhase z).eq_zero (Nat.le_zero.1 (R.isPhase z).1), (R'.isPhase z).eq_zero (Nat.le_zero.1 (R'.isPhase z).1)]
  have main (R : Relation I 0 k) : R.term ψ = productMean I k ψ := by
    rw [(same R (.trivial I 0 k)).term_eq, Relation.term_trivial,
      productMean_of_card_le (by simpa using config.card_le)]
  obtain rfl | ⟨R, hR⟩ := 𝓡.eq_empty_or_nonempty
  · have small : ¬(Relation.trivial I 0 k).IsLarge C ψ := fun large => by simpa using lists.complete _ large
    rw [sum_empty, sub_zero, ← main]
    exact (le_of_not_ge small).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [k.cast_nonneg (α := ℝ)]))
  · rw [sum_eq_single_of_mem R hR fun R' hR' ne => (ne (lists.distinct R' hR' R hR (same R' R))).elim, main,
      sub_self, norm_zero]
    positivity

/-- One round of the induction: Proposition 14.3, and then Proposition 14.2. -/
theorem expansion_succ : ForLargeK fun d C k => (∀ C' : ℝ, C' ≤ (140 * (C + 4 ^ d) : ℕ) → ExpansionHolds d C' k) →
    ∀ C' : ℝ, C' ≤ C → ExpansionHolds (d + 1) C' k := by
  for_large_k [inverse_of_expansion.comp (fun d C => inverseParameter (d + 1) C)
    (.of_le (fun d C => inverseParameter_le (d + 1) C) (by size_class)), expansion_of_inverse.succ]
  intro d C k ⟨inverse, expand⟩ ih
  refine expand (inverse (by have := (height_spec (d + 1) C).1; omega) (ih _ (Nat.cast_le.2 ?_)))
  have : (d + 1) * (d + 1) ≤ 4 ^ d :=
    (Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self).trans_eq (mul_pow 2 2 d).symm
  linarith [inverseParameter_le (d + 1) C, (d * d).zero_le, d.zero_le, C.zero_le]

/-- **Theorem 13.2.** Polynomial relations explain all the dependence among functions of the shares. -/
theorem expansion : Expansion := by
  obtain ⟨a, h⟩ := (ForLargeK.induction (P := fun d C k => ∀ C' : ℝ, C' ≤ C → ExpansionHolds d C' k)
    (fun _ k C' _ => expansion_zero C' k) expansion_succ).exists_const
  refine ⟨a, fun d k C hC large => ?_⟩
  obtain rfl | pos := d.eq_zero_or_pos
  exacts [expansion_zero C k, h d k C pos hC large C (Nat.le_ceil C)]

end ShamirLeakage
