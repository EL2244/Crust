import Mathlib

/-! # Interpolating the sign (Step 3 of Lemma 11.1)

The sign `(-1) ^ j` is not a polynomial of low degree, but on a short interval it agrees with one. In the basis of
binomial coefficients this polynomial has integer coefficients, and they are not too large. -/

namespace Superlinear.Crossing
open Finset

/-- The polynomial with the coefficients `c` in the basis of binomial coefficients, at the point `j`. -/
def newton (c : ℕ → ℤ) (j : ℕ) : ℤ := ∑ i ∈ range (j + 1), j.choose i * c i

theorem abs_newton_le {c : ℕ → ℤ} {b : ℤ} (small : ∀ i, |c i| ≤ b) (j : ℕ) : |newton c j| ≤ 2 ^ j * b :=
  calc _ ≤ ∑ i ∈ range (j + 1), |j.choose i * c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (j + 1), j.choose i * b := sum_le_sum fun i _ => by grw [abs_mul, Nat.abs_cast, small]
    _ = 2 ^ j * b := by rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- The coefficients of the polynomial whose constant term is `x`, and whose differences have the coefficients `c`. -/
def antidifference (x : ℤ) (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => x
  | i + 1 => c i

/-- Pascal's rule. -/
theorem newton_antidifference_succ (x : ℤ) (c : ℕ → ℤ) (j : ℕ) :
    newton (antidifference x c) (j + 1) = newton (antidifference x c) j + newton c j :=
  sum_choose_succ_mul (fun i _ => antidifference x c i) j

/-- The constant term can be chosen to give any `value` at the point `low`. -/
theorem exists_constant_term {c : ℕ → ℤ} {b : ℤ} (small : ∀ i, |c i| ≤ b) (low : ℕ) (value : ℤ) :
    ∃ x, |x| ≤ |value| + 2 ^ low * b ∧ newton (antidifference x c) low = value := by
  have linear (x : ℤ) (j : ℕ) : newton (antidifference x c) j = x + newton (antidifference 0 c) j := by
    induction j with
    | zero => simp [newton, antidifference]
    | succ j ih => rw [newton_antidifference_succ, newton_antidifference_succ, ih, add_assoc]
  have small : ∀ i, |antidifference 0 c i| ≤ b
    | 0 => abs_zero.trans_le ((abs_nonneg _).trans (small 0))
    | i + 1 => small i
  refine ⟨value - newton (antidifference 0 c) low, ?_, by rw [linear, sub_add_cancel]⟩
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_newton_le small low))

/-- On the `D` points from `low` on, `s * (-1) ^ j` agrees with a polynomial of degree below `D`, whose coefficients are
integers of moderate size. -/
theorem interpolate_sign (low D : ℕ) (s : ℤ) : ∃ c : ℕ → ℤ,
    (∀ i, D ≤ i → c i = 0) ∧ (∀ i, |c i| ≤ 2 ^ ((low + 2) * D) * |s|) ∧
    ∀ j < D, newton c (low + j) = s * (-1) ^ (low + j) := by
  induction D generalizing s with
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | succ D ih =>
    -- The differences of the polynomial interpolate those of the sign, and the constant term fixes the first value.
    obtain ⟨c, degree, small, differences⟩ := ih (-2 * s)
    obtain ⟨x, constant, first⟩ := exists_constant_term small low (s * (-1) ^ low)
    refine ⟨antidifference x c, ?degree, ?size, fun j => ?agrees⟩
    case degree =>
      rintro (_ | i) high
      exacts [by omega, degree i (by omega)]
    case size =>
      rw [abs_mul (-2), show |(-2 : ℤ)| = 2 by decide] at small constant
      rw [abs_mul, abs_neg_one_pow, mul_one] at constant
      rw [show (2 : ℤ) ^ ((low + 2) * (D + 1)) * |s| = 2 * (2 ^ low * (2 ^ ((low + 2) * D) * (2 * |s|))) by ring]
      have grows {y : ℤ} (nonneg : 0 ≤ y) (n : ℕ) : y ≤ 2 ^ n * y :=
        le_mul_of_one_le_left nonneg (one_le_pow₀ (by decide))
      have nonneg := abs_nonneg s
      have old := grows (y := 2 * |s|) (by omega) ((low + 2) * D)
      generalize (2 : ℤ) ^ ((low + 2) * D) * (2 * |s|) = b at small constant old ⊢
      have new := grows (y := b) (by omega) low
      rintro (_ | i)
      exacts [constant.trans (by omega), (small i).trans (by omega)]
    case agrees =>
      induction j with
      | zero => exact fun _ => first
      | succ j ih =>
        intro inside
        rw [← Nat.add_assoc, newton_antidifference_succ, ih (by omega), differences j (by omega)]
        ring

end Superlinear.Crossing
