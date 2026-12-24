import Mathlib
open Finset
namespace LeafProofGame

/-- AM-GM form: nonnegative z_j with sum ≤ t * a have product ≤ a^t. -/
theorem stratified_prod_le {ι : Type*} [Fintype ι] (z : ι → ℝ) (a : ℝ) (ha : 0 < a)
    (hz : ∀ j, 0 ≤ z j) (hsum : ∑ j, z j ≤ (Fintype.card ι : ℝ) * a) :
    ∏ j, z j ≤ a ^ Fintype.card ι := by
  have h1 : ∀ j, z j ≤ a * Real.exp (z j / a - 1) := by
    intro j
    have := Real.add_one_le_exp (z j / a - 1)
    have h2 : z j = a * (z j / a - 1 + 1) := by field_simp; ring
    calc z j = a * (z j / a - 1 + 1) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left this ha.le
  have h3 : ∑ j, (z j / a - 1) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_div]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, sub_nonpos]
    rwa [div_le_iff₀ ha]
  calc ∏ j, z j ≤ ∏ j, a * Real.exp (z j / a - 1) :=
        prod_le_prod₀ (fun j _ => hz j) (fun j _ => h1 j)
    _ = a ^ Fintype.card ι * Real.exp (∑ j, (z j / a - 1)) := by
        rw [prod_mul_distrib, Real.exp_sum]; simp
    _ ≤ a ^ Fintype.card ι * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr h3) (pow_pos ha _).le
    _ = _ := mul_one _

/-- Counting form. Domain = strata ι × offsets X; S is the agreement set with density ≤ a.
The number of query vectors (one offset per stratum) that land entirely in S is ≤ a^t * |X|^t. -/
theorem stratified_count {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
    [Nonempty X] (S : Finset (ι × X)) (a : ℝ) (ha : 0 < a)
    (hS : (#S : ℝ) ≤ a * (Fintype.card ι * Fintype.card X)) :
    (#{q : ι → X | ∀ j, (j, q j) ∈ S} : ℝ) ≤ a ^ Fintype.card ι * Fintype.card (ι → X) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have e1 : ({q : ι → X | ∀ j, (j, q j) ∈ S} : Finset _) =
      Fintype.piFinset (fun j => ({x : X | (j, x) ∈ S} : Finset X)) := by
    ext q; simp
  have e2 : ∑ j, #({x : X | (j, x) ∈ S} : Finset X) = #S := by
    simp_rw [card_filter]
    rw [← Fintype.sum_prod_type' (fun j x => if (j, x) ∈ S then 1 else 0)]
    simp
  have := stratified_prod_le (fun j => (#({x : X | (j, x) ∈ S} : Finset X) : ℝ))
    (a * Fintype.card X) (mul_pos ha hX) (fun j => Nat.cast_nonneg _)
    (by rw [← Nat.cast_sum, e2]; linarith)
  rw [e1, Fintype.card_piFinset, Nat.cast_prod, Fintype.card_fun, Nat.cast_pow, ← mul_pow]
  exact this

#print axioms stratified_prod_le
#print axioms stratified_count
end LeafProofGame
