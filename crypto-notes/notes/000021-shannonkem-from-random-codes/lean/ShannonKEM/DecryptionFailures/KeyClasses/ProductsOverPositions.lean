import Mathlib
/-! A product of factors that grow linearly in `z` is at least its first-order expansion in `z`. -/
namespace ShannonKEM.Overlaps
open Finset

/-- Moving each factor from `a i` towards `b i` by the fraction `z` raises the product by at least
its first-order term. -/
theorem first_order_le_prod {ι : Type} [DecidableEq ι] {a b : ι → ℚ} {z : ℚ}
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i) (z0 : 0 ≤ z) (s : Finset ι) :
    ∏ i ∈ s, a i + z * ∑ x ∈ s, (b x - a x) * ∏ i ∈ s.erase x, a i ≤
      ∏ i ∈ s, (a i + z * (b i - a i)) := by
  have gain (i) : 0 ≤ z * (b i - a i) := mul_nonneg z0 (sub_nonneg.2 (h i).2)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s new ih =>
    have others : ∑ x ∈ s, (b x - a x) * ∏ j ∈ (insert i s).erase x, a j =
        a i * ∑ x ∈ s, (b x - a x) * ∏ j ∈ s.erase x, a j := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [erase_insert_of_ne (by rintro rfl; exact new hx), prod_insert (by simp [new])]
      ring
    have grows : ∏ j ∈ s, a j ≤ ∏ j ∈ s, (a j + z * (b j - a j)) :=
      prod_le_prod₀ (fun j _ => (h j).1) fun j _ => le_add_of_nonneg_right (gain j)
    rw [prod_insert new, prod_insert new, sum_insert new, erase_insert new, others]
    linarith [mul_le_mul_of_nonneg_left ih (h i).1, mul_le_mul_of_nonneg_left grows (gain i)]

end ShannonKEM.Overlaps
