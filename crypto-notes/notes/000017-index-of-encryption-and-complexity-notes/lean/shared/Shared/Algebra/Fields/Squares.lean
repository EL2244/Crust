import Shared.Algebra.Fields.Basic

/-! Products and sums of squares in a finite field. -/

open Finset

variable {F : Type*} [Field F] [Fintype F]

namespace FiniteField

theorem isSquare_mul_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : IsSquare (a * b) ↔ (IsSquare a ↔ IsSquare b) := by
  by_cases hF : ringChar F = 2
  · simp only [isSquare_of_char_two hF]
  rw [isSquare_iff hF ha, isSquare_iff hF hb, isSquare_iff hF (mul_ne_zero ha hb), mul_pow]
  rcases pow_dichotomy hF ha with h | h <;> rcases pow_dichotomy hF hb with k | k <;> simp [h, k]

/-- A sum over squares, with each value counted as often as it occurs. -/
theorem sum_comp_sq [DecidableEq F] {M : Type*} [AddCommGroup M] (hF : ringChar F ≠ 2) (f : F → M) :
    ∑ x : F, f (x ^ 2) = ∑ a : F, (quadraticChar F a + 1) • f a := by
  rw [← sum_fiberwise univ (fun x : F => x ^ 2)]
  refine sum_congr rfl fun a _ => ?_
  rw [← quadraticChar_card_sqrts hF, natCast_zsmul, ← sum_const]
  exact sum_congr (by ext; simp) fun x hx => congrArg f (by simpa using hx)

open _root_.Polynomial in
/-- A nondegenerate binary quadratic form takes every value. -/
theorem exists_mul_sq_add_mul_sq_eq {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (c : F) :
    ∃ x y : F, a * x ^ 2 + b * y ^ 2 = c := by
  by_cases hF : ringChar F = 2
  · obtain ⟨x, hx⟩ := isSquare_of_char_two hF (c / a)
    exact ⟨x, 0, by rw [sq x, ← hx, mul_div_cancel₀ _ ha]; ring⟩
  obtain ⟨x, y, h⟩ := exists_root_sum_quadratic (f := C a * X ^ 2) (g := C b * X ^ 2 - C c)
    (by compute_degree!) (by compute_degree!) (odd_card_of_char_ne_two hF)
  exact ⟨x, y, by simpa [← add_sub_assoc, sub_eq_zero] using h⟩

end FiniteField
