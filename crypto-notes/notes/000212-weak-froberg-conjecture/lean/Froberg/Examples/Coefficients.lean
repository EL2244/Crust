import Froberg.Background.Series
/-!
# Computing the predictions

For forms of one degree, the coefficients of the predicted series are the alternating count of the introduction.
For a single quadric in characteristic two they obey a short recursion. The kernel evaluates both.
-/
namespace Froberg.Examples
open PowerSeries

/-! ## Forms of one degree -/

/-- The alternating count for m forms of degree d: the monomials of degree e, minus the products of a form with a
monomial, plus the relations that come from pairs of forms, and so on. -/
def alternatingCount (n m d e : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), if d * j ≤ e then (-1 : ℤ) ^ j * m.choose j * n.multichoose (e - d * j) else 0

theorem coeff_regularSeries (n m d e : ℕ) :
    coeff e (regularSeries n fun _ : Fin m => d) = alternatingCount n m d e := by
  have binomial : (1 - z ^ d) ^ m = ∑ j ∈ Finset.range (m + 1), ((-1) ^ j * m.choose j : ℝ) • z ^ (d * j) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, map_mul, map_pow, map_neg, map_one, map_natCast, neg_pow (z ^ d)]
    ring
  rw [regularSeries, Finset.prod_const, Finset.card_univ, Fintype.card_fin, binomial, Finset.sum_mul, map_sum,
    alternatingCount, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, coeff_smul, coeff_X_pow_mul', coeff_inv_one_sub_pow]
  split_ifs <;> simp

/-- **Equation (1.2)**, the series for 20 quadrics in 14 variables. -/
theorem count_twenty_quadrics :
    (List.range 7).map (alternatingCount 14 20 2) = [1, 14, 85, 280, 470, 28, -1658] := by
  unfold alternatingCount
  simp only [Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- The series for 200 quadrics in 100 variables is positive below degree 14, and no further. -/
theorem count_two_hundred_quadrics :
    (∀ e < 14, 0 < alternatingCount 100 200 2 e) ∧ alternatingCount 100 200 2 14 ≤ 0 := by
  simp only [alternatingCount, Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Five cubics in three variables have 15 multiples of degree 4, as many as there are monomials. -/
theorem count_five_cubics : alternatingCount 3 5 3 4 = 0 := by
  simp only [alternatingCount, Nat.multichoose_eq]
  decide +kernel

/-! ## One quadric in characteristic two -/

/-- The coefficients of (1 + z)^n / (1 + z²). -/
def booleanCount (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => n
  | e + 2 => n.choose (e + 2) - booleanCount n e

theorem coeff_booleanSeries (n e : ℕ) : coeff e (booleanSeries n 1 2) = booleanCount n e := by
  have recursion : booleanSeries n 1 2 = (1 + z) ^ n - z ^ 2 * booleanSeries n 1 2 := by
    rw [booleanSeries]
    linear_combination (1 + z) ^ n * one_add_mul_inv (d := 2) (by omega)
  induction e using booleanCount.induct <;> rw [recursion, map_sub, coeff_one_add_z_pow, coeff_X_pow_mul']
  case case3 e ih => simp [booleanCount, ih]
  all_goals simp [booleanCount]

/-- For twelve variables, the Boolean series stays positive up to degree 10, where it predicts 65. -/
theorem count_one_quadric : (∀ e ≤ 10, 0 < booleanCount 12 e) ∧ booleanCount 12 10 = 65 := by decide +kernel

end Froberg.Examples
