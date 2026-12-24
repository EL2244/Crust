import Shared.Algebra.Fields.Basic

/-! # Reading a coefficient from the values

Over a field with `Q` elements, each coefficient of a polynomial of degree below `Q` in each variable is a weighted sum
of its values. -/

noncomputable section

namespace RandomizedEncodings.PowerFilter

open Finset

variable {F : Type} [Field F] [Fintype F]

open Classical in
/-- The weight of the value at `x` in the coefficient of degree `l`. -/
def coeffWeight (l : ℕ) (x : F) : F := if l = 0 then (if x = 0 then 1 else 0) else -x ^ (Fintype.card F - 1 - l)

theorem sum_coeffWeight {l e : ℕ} (hl : l < Fintype.card F) (he : e < Fintype.card F) :
    ∑ x : F, coeffWeight l x * x ^ e = if e = l then 1 else 0 := by
  by_cases h0 : l = 0
  · rw [sum_eq_single (0 : F) (fun x _ hx => by simp [coeffWeight, h0, hx]) (by simp)]
    by_cases h : e = 0 <;> simp [coeffWeight, h0, h]
  · simp only [coeffWeight, ite_eq_right h0, neg_mul, ← pow_add, sum_neg_distrib, FiniteField.sum_pow]
    by_cases h : e = l
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, 1, by omega⟩, neg_neg]
    · rw [ite_eq_right h, ite_eq_right, neg_zero]
      rintro ⟨hne, c, hc⟩
      match c, hc with
      | 0, hc => omega
      | 1, hc => omega
      | c + 2, hc => rw [Nat.mul_add] at hc; omega

theorem sum_prod_coeffWeight {V : Type} [Fintype V] [DecidableEq V] {l e : V → ℕ} (hl : ∀ i, l i < Fintype.card F)
    (he : ∀ i, e i < Fintype.card F) :
    ∑ x : V → F, (∏ i, coeffWeight (l i) (x i)) * ∏ i, x i ^ e i = if e = l then 1 else 0 := by
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (x : F) => coeffWeight (l i) x * x ^ e i]
  simp only [sum_coeffWeight (hl _) (he _), Fintype.prod_boole, funext_iff]

variable [CharP F 2]

/-- All the binomial coefficients of `Q - 1` are odd. -/
theorem add_pow_card_sub_one (x y : F) :
    (x + y) ^ (Fintype.card F - 1) = ∑ l ∈ range (Fintype.card F), x ^ l * y ^ (Fintype.card F - 1 - l) := by
  have : 1 < Fintype.card F := Fintype.one_lt_card
  rw [← CharTwo.sub_eq_add]
  by_cases h : x = y
  · rw [h, geom_sum₂_self, FiniteField.cast_card_eq_zero, sub_self, zero_pow (by omega), zero_mul]
  · refine mul_right_cancel₀ (sub_ne_zero.2 h) ?_
    rw [geom_sum₂_mul, FiniteField.pow_card, FiniteField.pow_card,
      FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 h), one_mul]

/-- A weighted sum of `(Q - 1)`th powers along a line picks out one term of the binomial expansion. -/
theorem sum_coeffWeight_line {a : ℕ} (ha : a < Fintype.card F) (x y : F) :
    ∑ t : F, coeffWeight a t * (x + t * y) ^ (Fintype.card F - 1) = x ^ (Fintype.card F - 1 - a) * y ^ a := by
  simp only [add_comm x, add_pow_card_sub_one, mul_sum, mul_pow, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul]
  rw [sum_eq_single a (fun l hl hla => by simp [sum_coeffWeight ha (mem_range.1 hl), hla])
    fun h => (h (mem_range.2 ha)).elim, sum_coeffWeight ha ha, ite_eq_left rfl, one_mul, mul_comm]

end RandomizedEncodings.PowerFilter
